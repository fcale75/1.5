import ACSP.HurwitzCornerBasis

/-! # Recovering both missing entries from the two known blocks

Use the even action after projection and the action on the inverse
image of its simple submodule. No upper right coefficient or rank
is needed as a hypothesis.
-/
namespace ACSP.Hurwitz.Corner
open Words Machine Presentation
noncomputable section

variable {k : Type} [Field k] {W : Rep.{0} k H}
    (N : W →ₗ[k] W) (nil : ∀ x, N (N x) = 0)
    (comm : ∀ g x, N (W.ρ g x) = W.ρ g (N x))

open Large

def multiples (t : k) (v : ℕ → W) (i : ℕ) : W := t^(i%4) • v (i/4)

theorem powers (t : k) (poly : t^4 = 1+t) (v : ℕ → W) : Powers t (multiples t v) := by
  intro i _
  unfold multiples
  rw [← mul_smul,← pow_succ']
  split
  · rename_i h
    rw [h,poly,add_smul,one_smul,show (i-3)%4 = 0 by omega,show (i-2)%4 = 1 by omega,
      show (i-3)/4 = i/4 by omega,show (i-2)/4 = i/4 by omega,pow_zero,pow_one,one_smul]
  rw [show (i+1)%4 = i%4+1 by omega,show (i+1)/4 = i/4 by omega]

variable {V : Rep.{0} k H} (b : ℕ → W) (p : W →ₗ[k] V)

theorem project_column (kill : ∀ i < 256, 252 ≤ i → p (b i) = 0) (g : Bool) :
    p (decode b (largeColumn g 0)) =
      Formula.decode 5 (p ∘ b) (Formula.column 5 g 0) := by
  rw [decode,map_sum,Formula.decode,show count 5 = 252 from rfl]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by decide : 252 ≤ 256))
  · intro i hi
    obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hi
    split
    · exact kill i (Finset.mem_range.mp h) (by simpa using n)
    exact map_zero p
  intro i hi
  have lt := Finset.mem_range.mp hi
  have low (x y : ℕ) : (x ^^^ (y <<< 252)).testBit i = x.testBit i := by
    simp [Nat.testBit_shiftLeft,not_le.mpr lt]
  have bit : (largeColumn g 0).testBit i = (Formula.column 5 g 0).testBit i :=
    low (Formula.column 5 g 0) (product16 (extraEntry g (0/4)) (2^(0%4)))
  rw [bit]
  split
  · rfl
  exact (map_zero p).symm

theorem from_blocks [CharP k 2] (t : k) (pow : Powers t b)
    (e : W →ₗ[k] k) (v : W) (nv : v ≠ 0) (ev : e v = 0)
    (unit : e (b 0) = 1) (away : ∀ i < 256, 4 ≤ i → e (b i) = 0)
    (chi : H → kˣ) (top : ∀ g x, e (W.ρ g x) = (chi g : k) * e x)
    (line : ∀ g, W.ρ g v = (chi g : k) • v)
    (ker : p.ker = Submodule.span k {v})
    (eq : ∀ g x, p (W.ρ g x) = V.ρ g (p x))
    (kill : ∀ i < 256, 252 ≤ i → p (b i) = 0)
    (mass : ∀ g : Gen, V.ρ (PresentedGroup.of g) (p (b 0)) =
      Formula.decode 5 (p ∘ b) (Formula.column 5 g 0))
    (known : ∀ (g : Gen) i, i < 256 → 4 ≤ i →
      W.ρ (PresentedGroup.of g) (b i) = decode b (largeColumn g i)) : Columns64 b := by
  apply determined b e v nv ev unit away chi top line known _ (mass_multiples t b pow)
  intro g
  rw [← ker,LinearMap.mem_ker,map_sub,eq,project_column b p kill,mass,sub_self]

end
end ACSP.Hurwitz.Corner
