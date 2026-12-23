import ACSP.DegreeTower
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Flat.Stability

/-! # A finite dominant morphism of integral affine schemes is flat on a nonempty open -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

open scoped nonZeroDivisors

theorem open_flat_algebra (R A : Type) [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
    [Algebra R A] [IsNoetherianRing R] [Module.Finite R A]
    (inj : Function.Injective (algebraMap R A)) :
    ∃ a : A, a ≠ 0 ∧ Module.Flat R (Localization.Away a) := by
  have : Module.FinitePresentation R A := Module.finitePresentation_of_finite R A
  obtain ⟨r,hr,free,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    R⁰ (LocalizedModule.mkLinearMap R⁰ A) (FractionRing R)
  let a := algebraMap R A r
  let B := Localization.Away a
  have loc : IsLocalization (Algebra.algebraMapSubmonoid A (.powers r)) B := by
    rw [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization.Away a B)
  have : IsLocalizedModule (.powers r) (IsScalarTower.toAlgHom R A B).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr loc
  have : Module.Flat R (LocalizedModule.Away r A) :=
    Module.Flat.trans R (Localization (.powers r)) _
  refine ⟨a,?_,Module.Flat.of_linearEquiv (IsLocalizedModule.iso (.powers r)
    (IsScalarTower.toAlgHom R A B).toLinearMap).symm⟩
  exact fun h => nonZeroDivisors.ne_zero hr (inj (h.trans (map_zero _).symm))

theorem open_flat_spec {R A : CommRingCat.{0}} [IsDomain R] [IsDomain A] [IsNoetherianRing R]
    (u : R ⟶ A) (fin : u.hom.Finite) (inj : Function.Injective u.hom) :
    ∃ (U : Scheme) (_ : Nonempty U) (i : U ⟶ Spec A), IsOpenImmersion i ∧
      Flat (i ≫ Spec.map u) := by
  let := u.hom.toAlgebra
  have : Module.Finite R A := fin
  obtain ⟨a,ne,flat⟩ := open_flat_algebra R A inj
  let B := Localization.Away a
  have : IsDomain B := IsLocalization.Away.isDomain B ne
  let i := CommRingCat.ofHom (algebraMap A B)
  refine ⟨Spec (CommRingCat.of B),inferInstance,Spec.map i,?_,?_⟩
  · exact IsOpenImmersion.of_isLocalization a
  rw [← Spec.map_comp,Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr flat

end
end ACSP.FiniteDegree
