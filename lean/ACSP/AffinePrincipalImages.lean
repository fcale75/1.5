import ACSP.GenericFibreAction

/-! # Principal levels under the identification of rational points -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv IntegralRows Hermitian
noncomputable section
variable {R G Δ T : Type} [CommRing R] [HopfAlgebra ℤ R] [Algebra.FiniteType ℤ R]
    [Group G] [Group Δ] [Fintype T] [DecidableEq T]
    {i : Δ →* G} {A : Δ →* Module.End ℤ (T → ℤ)}
    (L : IntegralModel i A) (e : Points R ℚ ≃* G)
    (eq : regular R = coordinateAlgebra (L.coords ∘ e))

def principalImage (e : Points R ℚ ≃* G) (n : ℕ+) : Subgroup G :=
  (level R n).toSubgroup.map (e.toMonoidHom.comp (base R ℚ))

include L eq in
theorem cofinal_images :
    (∀ n, ∃ m, principalImage e m ≤ (subgroup A n).toSubgroup.map i) ∧
    (∀ n, ∃ m, (subgroup A m).toSubgroup.map i ≤ principalImage e n) := by
  obtain ⟨t,h⟩ := generators R
  have same : coordinateAlgebra (model R t h).coords = coordinateAlgebra (L.transport e).coords :=
    (regular_eq R t h).symm.trans eq
  let X := model R t h
  let Y := AffineCoordinates.matrix (L.transport e)
  constructor
  · intro n
    obtain ⟨m,hm⟩ := X.refine Y (expressed_of_le same.ge) n
    refine ⟨m,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,ey⟩ := hm x hx
    refine ⟨y,hy,?_⟩
    exact (e.apply_symm_apply (i y)).symm.trans (congrArg e ey.symm)
  intro n
  obtain ⟨m,hm⟩ := Y.refine X (expressed_of_le same.le) n
  refine ⟨m,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,ex⟩ := hm y hy
  exact ⟨x,hx,(congrArg e ex.symm).trans (e.apply_symm_apply (i y))⟩

end
end ACSP.Arithmetic.Principal.AffineGroup
