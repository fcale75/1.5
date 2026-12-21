import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import ACSP.FiniteKernelPoints

/-! # Global functions after base change to an affine scheme

On a proper integral variety a rational point identifies the field of
global functions with the ground field. Flat base change gives the
same conclusion over every test algebra, including nonreduced ones. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ X}
set_option maxHeartbeats 900000

theorem proper_functions [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    (rat : e ≫ p = 𝟙 _) : IsIso p.appTop := by
  let := (isField_of_universallyClosed k p).toField
  have eq : p.appTop ≫ e.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop,rat,Scheme.Hom.id_appTop]
  have inj : Function.Injective e.appTop.hom := by
    let t := e.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    exact fun _ _ h => t.hom.injective
      (congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom h)
  refine ⟨e.appTop,eq,?_⟩
  ext x
  apply inj
  exact congrArg (fun f : Γ(Spec (CommRingCat.of k),⊤) ⟶ Γ(Spec (CommRingCat.of k),⊤) =>
    f.hom (e.appTop.hom x)) eq

theorem qcqs_functions {T S : Scheme.{0}} [IsAffine T] [IsAffine S]
    {a : X ⟶ S} {b : T ⟶ S} {r : Y ⟶ X} {s : Y ⟶ T}
    [QuasiCompact a] [QuasiSeparated a] [Flat b]
    (sq : IsPullback r s a b) :
    IsPushout a.appTop b.appTop r.appTop s.appTop := by
  simp only [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE]
  have h : (⊤ : Y.Opens) = r ⁻¹ᵁ ⊤ ⊓ s ⁻¹ᵁ ⊤ := by simp
  apply (isIso_pushoutSection_iff sq (US := ⊤) (UT := ⊤) (UX := ⊤) le_rfl le_rfl h).mp
  exact isIso_pushoutSection_of_isQuasiSeparated_of_flat_right sq _ _ h
    (isAffineOpen_top _) (isAffineOpen_top _)
    (a.isCompact_preimage (isAffineOpen_top _).isCompact)
    (a.isQuasiSeparated_preimage (isAffineOpen_top _).isQuasiSeparated)

theorem proper_product_functions [AlgebraicGeometry.IsIntegral X] [IsProper p]
    (rat : e ≫ p = 𝟙 _) {r : Y ⟶ X} {s : Y ⟶ (base k A).left}
    (sq : IsPullback r s p (base k A).hom) : IsIso s.appTop := by
  have : IsAffine (base k A).left := isAffine_Spec _
  have : Flat (base k A).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    apply Flat.SpecMap_iff.mpr
    change (algebraMap k A).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  exact (qcqs_functions sq).isIso_inr_of_isIso (proper_functions rat)

end
end ACSP.Inversion.ProjectivePair.Cech
