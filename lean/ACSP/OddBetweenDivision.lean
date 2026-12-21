import ACSP.OddDescentBetween

/-! # Factoring a descended map through odd multiplication -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {R W Z X Y : Type} [Ring R] [Ring W] [AddCommGroup Z]
    [AddCommGroup X] [AddCommGroup Y] (ι : R →+* W) (E : R →+* AddMonoid.End Z)
    (φ : Z →+ X) (ψ : Z →+ Y)

namespace Between
variable {ι E φ ψ} (surj : ∀ n : ℕ, Odd n → Function.Surjective (n • φ))

include surj in
theorem criterion {n : ℕ} (odd : Odd n) (u : R) {x : W} (hu : ι u = n • x)
    (kill : ∀ z, n • φ z = 0 → ψ (E u z) = 0) :
    ∃ f : between ι E φ ψ, matrix ι E φ ψ f = x := by
  let b := ψ.comp (E u)
  have le : (n • φ).ker ≤ b.ker := fun z hz => kill z hz
  let h := (n • φ).liftOfSurjective (surj n odd) ⟨b,le⟩
  refine ⟨⟨(x,h),n,odd,u,hu,?_⟩,rfl⟩
  intro z
  change ψ (E u z) = n • h (φ z)
  rw [← map_nsmul h]
  exact ((n • φ).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (surj n odd))
    ⟨b,le⟩ z).symm

variable [Module ℚ W]

include surj in
theorem factor (inj : Function.Injective ι)
    (p : ℕ) (hp : p.Prime) (odd : Odd p)
    (f : between ι E φ ψ) (zero : ∀ x, p • x = 0 → point ι E φ ψ f x = 0) :
    ∃ g, f = p • g := by
  let x := (p : ℚ)⁻¹ • matrix ι E φ ψ f
  have eq : p • x = matrix ι E φ ψ f := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hp.ne_zero) _
  obtain ⟨n,on,u,hu,h⟩ := spec f
  have kill (z) (hz : (n*p) • φ z = 0) : ψ (E u z) = 0 := by
    rw [h,← map_nsmul]
    apply zero
    rw [mul_smul,smul_comm] at hz
    exact hz
  obtain ⟨g,hg⟩ := criterion (ι := ι) surj (on.mul odd) u
    (x := x) (by rw [mul_smul,eq,hu]) (E := E) (ψ := ψ) kill
  refine ⟨g,faithful inj surj ?_⟩
  rw [map_nsmul,hg,eq]

end Between

end
end ACSP.Inversion.Integrality
