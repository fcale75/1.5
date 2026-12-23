import ACSP.HurwitzMissingEntries

/-! # Multiples of the mass at zero

Multiplication by t moves a bit one place along, except in the last
place of a coefficient where t⁴ = 1 + t. Check this recursion on the
proposed columns so only the first column modulo the line is needed.
-/
namespace ACSP.Hurwitz.Corner
open Words Machine Presentation
noncomputable section

variable {k : Type} [Field k] {W : Rep.{0} k H}
    (N : W →ₗ[k] W) (nil : ∀ x, N (N x) = 0)
    (comm : ∀ g x, N (W.ρ g x) = W.ρ g (N x))

open Large

def stepBit (i : ℕ) : ℕ :=
  if i%4 = 3 then (2^(i-3)) ^^^ (2^(i-2)) else 2^(i+1)

def advance (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => advance x n ^^^ (if x.testBit n then stepBit n else 0)

def Powers (t : k) (b : ℕ → W) : Prop :=
  ∀ i < 256, t • b i = if i%4 = 3 then b (i-3) + b (i-2) else b (i+1)

variable [CharP k 2] (t : k) (b : ℕ → W) (pow : Powers t b)
include pow in
theorem decoded_step (i : ℕ) (hi : i < 256) :
    decode b (stepBit i) = t • b i := by
  rw [pow i hi,stepBit]
  split
  · rw [decode_add,decode_power b _ (by omega),decode_power b _ (by omega)]
  exact decode_power b _ (by omega)

include pow in
theorem decoded_advance (x : ℕ) : decode b (advance x 256) = t • decode b x := by
  have zero : decode b 0 = 0 := linear_zero W _ (decode_add b)
  suffices h : ∀ n ≤ 256, decode b (advance x n) =
      t • (∑ i ∈ Finset.range n, if x.testBit i then b i else 0) from h _ le_rfl
  intro n
  induction n with
  | zero => intro _; simp [advance,zero]
  | succ n ih =>
    intro hn
    rw [advance,decode_add,ih (by omega),Finset.sum_range_succ,smul_add]
    split
    · rw [decoded_step t b pow n hn]
    rw [zero,smul_zero]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem mass_steps :
    (List.range 3).all (fun i => decide (∀ g : Bool,
      forwardColumn large g (i+1) = advance (forwardColumn large g i) 256)) = true := by
  decide +kernel

include pow in
theorem mass_multiples (g : Gen) (i : ℕ) (hi : i < 4) :
    ∃ a : k, b i = a • b 0 ∧
      decode b (largeColumn g i) = a • decode b (largeColumn g 0) := by
  induction i with
  | zero => exact ⟨1,(one_smul _ _).symm,(one_smul _ _).symm⟩
  | succ i ih =>
    obtain ⟨a,ha,hb⟩ := ih (by omega)
    have step := List.all_eq_true.mp mass_steps i (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at step
    refine ⟨t*a,?_,?_⟩
    · rw [mul_smul,← ha,pow i (by omega),ite_eq_right (by omega)]
    rw [← large_column g (i+1) (by omega),step g,decoded_advance t b pow,
      large_column g i (by omega),hb,mul_smul]

end
end ACSP.Hurwitz.Corner
