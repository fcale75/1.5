import ACSP.HurwitzTestMass
import ACSP.HurwitzCentralShear

/-! # Testing a proposed action before imposing the relations

The two proposed operators are invertible. They need not yet give
a representation of the presented group. Compare their columns and
deduce the action of each word on the chosen point mass.
-/
namespace ACSP.Hurwitz.Corner
open Words Machine Presentation
noncomputable section

variable {k : Type} [Field k] {W : Rep.{0} k H}
    (N : W →ₗ[k] W) (nil : ∀ x, N (N x) = 0)
    (comm : ∀ g x, N (W.ρ g x) = W.ρ g (N x))

open Large
variable [CharP k 2] (b : ℕ → W)

omit [CharP k 2] in
theorem decode_power (i : ℕ) (hi : i < 256) : decode b (2^i) = b i := by
  simp [decode,Nat.testBit_two_pow,hi]

omit [CharP k 2] in
theorem trim (x : ℕ) : decode b (x &&& (2^256-1)) = decode b x := by
  unfold decode
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (Finset.mem_range.mp hi),
    Bool.and_true]

theorem forward_linear (T : W →ₗ[k] W) (m : ℕ)
    (cols : ∀ i < 256, decode b (act 8 m (2^i)) = T (b i)) (x : ℕ) :
    decode b (act 8 m x) = T (decode b x) := by
  have cl : clean 8 = true := by decide +kernel
  have z : act 8 m 0 = 0 := by
    have h := act_xor 8 cl m 0 0
    rwa [Nat.xor_self,Nat.xor_self] at h
  have dz : decode b 0 = 0 := linear_zero W _ (decode_add b)
  have t : act 8 m (x &&& (2^256-1)) = act 8 m x := truncate 8 m x
  rw [← trim b x,← t]
  refine by_columns (fun i => decode b (act 8 m i) = T (decode b i)) ?_ ?_ 256 ?_ _
    (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity))
  · intro y w hy hw
    rw [act_xor 8 cl,decode_add,decode_add,map_add,hy,hw]
  · rw [z,dz,map_zero]
  intro i hi
  rw [cols i hi,decode_power b i hi]

def checkModel (g : H × Multiplicative k) (m u : ℕ)
    (ck : verify 8 256 m u = true)
    (cols : ∀ i < 256, decode b (act 8 m (2^i)) = change N g (b i)) :
    Model (decode b) where
  perm := permutation N nil comm g
  code := ⟨act 8 m,act 8 u⟩
  forward := forward_linear b (change N g) m cols
  reverse := by
    apply forward_linear b (change N g⁻¹) u
    intro i hi
    have eq := List.all_eq_true.mp ck i (List.mem_range.mpr hi)
    simp only [ite_eq_left hi,beq_iff_eq] at eq
    have e := forward_linear b (change N g) m cols (act 8 u (2^i))
    rw [eq,decode_power b i hi] at e
    rw [e,← change_mul N nil comm,inv_mul_cancel,change_one]

include nil comm in
theorem corners (a : Gen → k) (nz : N (b 0) ≠ 0)
    (columns : ∀ (g : Gen) i, i < 256 →
      change N (PresentedGroup.of g,Multiplicative.ofAdd (a g)) (b i) =
        decode b (largeColumn g i)) :
    ∀ i, a i = 0 := by
  have ck := large_checks
  simp only [checks,Bool.and_eq_true] at ck
  have col (g : Gen) (i : ℕ) (hi : i < 256) :
      decode b (forwardColumn large g i) =
        change N (PresentedGroup.of g,Multiplicative.ofAdd (a g)) (b i) := by
    rw [large_column g i hi,columns g i hi]
  let l := checkModel N nil comm b (A,Multiplicative.ofAdd (a false))
    large.a large.ai ck.1.2 (col false)
  let r := checkModel N nil comm b (B,Multiplicative.ofAdd (a true))
    large.b large.bi ck.2 (col true)
  have one : decode b 1 = b 0 := decode_power b 0 (by decide)
  apply forced N nil comm a (decode b 1) (by rw [one]; exact nz)
  exact run_mass l r rfl rfl

end
end ACSP.Hurwitz.Corner
