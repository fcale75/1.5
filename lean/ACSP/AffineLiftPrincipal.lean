import ACSP.AffinePrincipalImages

/-! # Recovering an actual congruence subgroup of the integer points -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv
noncomputable section
variable {R G : Type} [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    [Group G] (e : Points R ℚ ≃* G) (Γ : Subgroup G)

theorem lift_principal (n m : ℕ+) (upper : Γ ≤ principalImage e n)
    (lower : principalImage e m ≤ Γ) :
    ∃ Δ : Subgroup (Points R ℤ), Δ ≤ (level R n).toSubgroup ∧
      (level R m).toSubgroup ≤ Δ ∧ Δ.map (e.toMonoidHom.comp (base R ℚ)) = Γ := by
  let j := e.toMonoidHom.comp (base R ℚ)
  have inj : Function.Injective j := e.injective.comp (rational_injective R)
  refine ⟨Γ.comap j,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := upper (show j x ∈ Γ from hx)
    exact inj he ▸ hy
  · exact (Subgroup.map_le_iff_le_comap).mp lower
  apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr le_rfl)
  intro x hx
  obtain ⟨y,_,he⟩ := upper hx
  exact ⟨y,show j y ∈ Γ from (show j y = x from he).symm ▸ hx,he⟩

end
end ACSP.Arithmetic.Principal.AffineGroup
