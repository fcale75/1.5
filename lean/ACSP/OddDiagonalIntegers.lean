import ACSP.OddDiagonalCoordinates
import ACSP.CompactIntegers

/-! # Using the integers of the field cut out by the local residual action -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix Classical
noncomputable section
variable {W G Y k R Ω : Type} [Group W] [Group G] [Group Y] [Field k]
    [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : W →* Y} {ε : Quadratic W} {w : W}


open IntermediateField
theorem integer_rings (R K Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω]
    [Algebra R Ω] [IsScalarTower R K Ω] [IsGalois K Ω] [CharZero K] :
    IntegerRings (AlgEquiv.restrictScalarsHom R (S := K) (A := Ω)) := by
  intro H op
  let E := fixedField H
  have fd : FiniteDimensional K E := by
    let U : ClosedSubgroup Gal(Ω/K) := ⟨H,H.isClosed_of_isOpen op⟩
    apply (InfiniteGalois.isOpen_iff_finite E).mp
    rw [show E.fixingSubgroup = H from InfiniteGalois.fixingSubgroup_fixedField U]
    exact op
  let _ := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply R K Ω a).trans
      (IsScalarTower.algebraMap_apply K E Ω (algebraMap R K a))
  let A := integralClosure R E
  let j := (IsScalarTower.toAlgHom R E Ω).comp A.val
  have inj : Function.Injective j := (algebraMap E Ω).injective.comp Subtype.val_injective
  refine ⟨A,inferInstance,inferInstance,inferInstance,LocalHamilton.local_extension R K E,
    j,inj,?_,?_⟩
  · intro y
    change IsIntegral R (algebraMap E Ω y.val)
    exact isIntegral_algebraMap_iff.mpr y.property
  · intro z hz h
    let y : E := ⟨z,(mem_fixedField_iff H z).mpr h⟩
    have int : IsIntegral R y := (isIntegral_algebraMap_iff (B := Ω)).mp hz
    exact ⟨⟨y,int⟩,rfl⟩

end
end ACSP.TwoLines
