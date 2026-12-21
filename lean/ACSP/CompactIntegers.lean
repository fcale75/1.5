import ACSP.CompactDomain

/-! # Integral closure of a compact discrete valuation ring in a finite separable extension -/
namespace ACSP.LocalHamilton
open Topology
noncomputable section

theorem local_extension (R K L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (integralClosure R L) := by
  let S := integralClosure R L
  have inj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have := IsIntegralClosure.finite R K L S
  have := IsIntegralClosure.module_free R K L S
  have := integralClosure.isDedekindDomain R K L
  have := module_local R S
  have incl : Function.Injective (algebraMap R S) :=
    fun _ _ he => inj (congrArg (fun x : S => x.val) he)
  have nf : ¬ IsField S := fun fld =>
    IsDiscreteValuationRing.not_isField R (isField_of_isIntegral_of_isField incl fld)
  exact ((IsDiscreteValuationRing.TFAE S nf).out 1 3).mpr (integralClosure.isDedekindDomain R K L)

end
end ACSP.LocalHamilton

