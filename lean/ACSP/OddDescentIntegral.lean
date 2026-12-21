import ACSP.OddDescentAction

/-! # Dividing a descended endomorphism that kills the p-torsion -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {R W Y X : Type} [Ring R] [Ring W] [AddCommGroup Y] [AddCommGroup X]
    {ι : R →+* W} {E : R →+* AddMonoid.End Y} {φ : Y →+ X}
    {x z : W} {f g : AddMonoid.End X}

variable (inj : Function.Injective ι) (surj : ∀ n : ℕ, Odd n → Function.Surjective (n • φ))



variable [Module ℚ W]

include surj inj in
theorem descend_divide (p : ℕ) (hp : p.Prime) (odd : Odd p)
    (u : descentRing ι E φ) (zero : ∀ x, p • x = 0 → evaluate E inj surj u x = 0) :
    ∃ z : descentRing ι E φ, u.val = p • z.val := by
  let z := (p : ℚ)⁻¹ • u.val
  have eq : p • z = u.val := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hp.ne_zero) _
  obtain ⟨n,on,a,ha,h⟩ := value_spec u
  have mem : z ∈ descentRing ι E φ := by
    apply descend_criterion surj (on.mul odd) a (by rw [mul_smul,eq,ha])
    intro y hy
    rw [h,← map_nsmul]
    apply zero
    rw [mul_smul,smul_comm] at hy
    exact hy
  exact ⟨⟨z,mem⟩,eq.symm⟩

include surj in
theorem descend_full (E : R →+* AddMonoid.End Y)
    (dense : ∀ x : W, ∃ n : ℕ, n ≠ 0 ∧ ∃ u : R, ι u = n • x)
    (d : ℕ) (nz : d ≠ 0) (kill : ∀ y, φ y = 0 → d • y = 0) :
    Submodule.span ℚ (descentRing ι E φ : Set W) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n,hn,u,hu⟩ := dense x
  have mem : (d*n) • x ∈ descentRing ι E φ := by
    apply descend_criterion surj odd_one (d • u) (by rw [map_nsmul,hu,one_smul,mul_smul])
    intro y hy
    rw [one_smul] at hy
    rw [map_nsmul E]
    change φ (d • E u y) = 0
    rw [← map_nsmul,kill y hy,map_zero,map_zero]
  have h := Submodule.smul_mem (Submodule.span ℚ (descentRing ι E φ : Set W))
    ((↑(d*n) : ℚ)⁻¹) (Submodule.subset_span mem)
  rwa [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (mul_ne_zero nz hn))] at h


end
end ACSP.Inversion.Integrality

