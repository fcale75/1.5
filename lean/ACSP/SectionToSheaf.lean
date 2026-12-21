import ACSP.SheafFirstConnecting
import ACSP.ThetaResolution

/-! # The quotient of global sections computes first sheaf cohomology over k -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
noncomputable section
local instance hasExtSections (X : Scheme.{0}) :
    HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} X) := HasExt.standard _
variable {X : Scheme.{0}} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {S : ShortComplex X.Modules} (ex : S.ShortExact)

set_option maxHeartbeats 1200000

theorem scalar_commutes {L N : X.Modules} (f : L ⟶ N) (a : k) :
    scalarMap p L a ≫ f = f ≫ scalarMap p N a := by
  ext U x
  exact map_smul (onSections p f U) a (show Sections p L U from x)

def scalarOnSequence (S : ShortComplex X.Modules) (a : k) :
    S.map (additiveSheaf X) ⟶ S.map (additiveSheaf X) where
  τ₁ := (additiveSheaf X).map (scalarMap p S.X₁ a)
  τ₂ := (additiveSheaf X).map (scalarMap p S.X₂ a)
  τ₃ := (additiveSheaf X).map (scalarMap p S.X₃ a)
  comm₁₂ := by
    change _ ≫ (additiveSheaf X).map S.f = (additiveSheaf X).map S.f ≫ _
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,scalar_commutes]
  comm₂₃ := by
    change _ ≫ (additiveSheaf X).map S.g = (additiveSheaf X).map S.g ≫ _
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,scalar_commutes]

def sectionBoundary (ex : S.ShortExact) :
    Sections p S.X₃ ⊤ →ₗ[k] sheafFirst p S.X₁ where
  toFun := (wholeObject X).connect (additive_exact ex)
  map_add' x y := map_add ((wholeObject X).connect (additive_exact ex)) x y
  map_smul' a x := ((wholeObject X).connect_natural
    (additive_exact ex) (scalarOnSequence p S a) x).symm

include ex in
theorem sectionBoundary_kernel :
    (sectionBoundary p ex).ker = (onSections p S.g ⊤).range := by
  ext x
  exact (wholeObject X).connect_eq_zero (additive_exact ex) x

include ex in
theorem sectionBoundary_onto [TopCat.Presheaf.IsFlasque S.X₂.presheaf] :
    Function.Surjective (sectionBoundary p ex) := by
  have : TopCat.Sheaf.IsFlasque ((S.map (additiveSheaf X)).X₂) :=
    ‹TopCat.Presheaf.IsFlasque S.X₂.presheaf›
  exact (wholeObject X).connect_onto (additive_exact ex)

def sectionToSheaf (ex : S.ShortExact) [TopCat.Presheaf.IsFlasque S.X₂.presheaf] :
    sectionQuotient p S ≃ₗ[k] sheafFirst p S.X₁ :=
  (Submodule.quotEquivOfEq _ _ (sectionBoundary_kernel p ex).symm).trans
    ((sectionBoundary p ex).quotKerEquivOfSurjective (sectionBoundary_onto p ex))

end
end ACSP.Inversion.ProjectivePair.Cech
