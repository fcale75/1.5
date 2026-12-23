import ACSP.SnapperCohomologyBound
import ACSP.CoherentEulerIso
import ACSP.FrameOnOver
import ACSP.OpenFrameExtension
import ACSP.LineBundleSections
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.CohomologyEulerCharacteristic

/-! # The two Euler characteristic conventions

The cohomology groups are the same Ext groups, formed in different
universes. Changing universe respects the action of the ground field
because scalar multiplication is induced by the same map of sheaves.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Inversion Inversion.ProjectivePair Cech Cech.LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Zariski.CohomologyFunctor.ZariskiCohomology Coefficient.ModulePresheaf
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] hasExtForEuler

section
variable {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{0} C] [HasExt.{1} C]
variable {U V : C} {n : ℕ}

theorem change_add (a b : Ext.{1} U V n) :
    Ext.chgUniv.{0} (a+b) = Ext.chgUniv.{0} a + Ext.chgUniv.{0} b := by
  let := HasDerivedCategory.standard C
  apply Ext.ext
  rw [Ext.add_hom]
  simp only [Ext.hom,Ext.homEquiv_chgUniv]
  exact Ext.add_hom a b

theorem change_map (a : Ext.{1} U V n) (f : V ⟶ V) :
    Ext.chgUniv.{0} (a.comp (Ext.mk₀ f) (add_zero n)) =
      (Ext.chgUniv.{0} a).comp (Ext.mk₀ f) (add_zero n) := by
  let := HasDerivedCategory.standard C
  apply Ext.ext
  rw [Ext.comp_hom (Ext.chgUniv.{0} a),Ext.mk₀_hom]
  simp only [Ext.hom,Ext.homEquiv_chgUniv]
  rw [← Ext.hom,Ext.comp_hom,Ext.mk₀_hom]

end

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
    (M : X.Modules) (n : ℕ)

def coefficientEquiv : sheafGroup p M n ≃ₗ[k]
    ((coefficientCohomologyFunctor (schemeCoefficientMap p) n).obj M) where
  toEquiv := Ext.chgUniv.{0,1} (X := (wholeObject X).A) (Y := (additiveSheaf X).obj M) (n := n)
  map_add' a b := change_add (show higherExt M n from a) b
  map_smul' r a := by
    exact change_map (show higherExt M n from a) ((additiveSheaf X).map (scalarMap p M r))

theorem dimension_coefficient : dimension p M n =
    Module.finrank k ((coefficientCohomologyFunctor (schemeCoefficientMap p) n).obj M) :=
  (coefficientEquiv p M n).finrank_eq

theorem vanishing_coefficient :
    Subsingleton (sheafGroup p M n) ↔ Subsingleton (Zariski.Cohomology.ZariskiCohomology.H M n) :=
  ⟨fun _ => (coefficientEquiv p M n).surjective.subsingleton,
   fun h => by
     have : Subsingleton ((coefficientCohomologyFunctor (schemeCoefficientMap p) n).obj M) := h
     exact (coefficientEquiv p M n).injective.subsingleton⟩

open Line.Bundles

private def restriction (U : X.Opens) :
    (Scheme.Modules.overEquiv U).functor.obj (M.over U) ≅
      (Scheme.Modules.pullback U.ι).obj M :=
  (Scheme.Modules.overFunctorEquiv U).app M ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M

theorem trivial_iff_frame (U : X.Opens) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ structureModule U.toScheme) ↔
      ∃ e : Γ(M,U), FrameOn M U e := by
  constructor
  · rintro ⟨i⟩
    let a := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (functions X) ≪≫
      structureModulePullbackIso U.ι ≪≫ i.symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm
    let b : onOpen (functions X) U ≅ onOpen M U := (Scheme.Modules.pushforward U.ι).mapIso a
    have h := frame_iso b (toOpen_frame (functions_frame U))
    obtain ⟨e,he⟩ := (toOpen_bijective M (le_refl U)).surjective
      (b.hom.app U ((toOpen (functions X) U).app U (constantOne U)))
    rw [← he] at h
    refine ⟨e,fun V j => ?_⟩
    have hv := h V j
    rw [← naturality] at hv
    unfold TensorFrame.Generator at hv ⊢
    rw [show (fun r : Γ(X,V) => r • (toOpen M U).app V (res M j e)) =
        (toOpen M U).app V ∘ (fun r : Γ(X,V) => r • res M j e) from
      funext fun r => ((toOpen M U).app_smul r _).symm] at hv
    exact (Function.Bijective.of_comp_iff' (toOpen_bijective M j) _).mp hv
  · rintro ⟨e,h⟩
    let i : M.over U ≅ (functions X).over U :=
      (frameGenerator h).symm ≪≫ frameGenerator (functions_frame U)
    exact ⟨(restriction M U).symm ≪≫ (Scheme.Modules.overEquiv U).functor.mapIso i ≪≫
      restriction (functions X) U ≪≫ structureModulePullbackIso U.ι⟩

def asLineBundle (l : locallyFreeOne M) : Line.Bundles.LineBundle X :=
  ⟨M,fun x => by
    obtain ⟨U,hx,h⟩ := l x
    exact ⟨U,hx,(trivial_iff_frame M U).mpr h⟩⟩

theorem line_of_bundle (L : Line.Bundles.LineBundle X) : locallyFreeOne L.sheaf := by
  intro x
  obtain ⟨U,hx,h⟩ := L.locallyTrivial x
  exact ⟨U,hx,(trivial_iff_frame _ U).mp h⟩

open FiniteDegree CohomologyEulerCharacteristic
variable [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

theorem euler_coefficient {L : Y.left.Modules} (l : locallyFreeOne L) :
    coherentEuler Y.hom (numericalDimension Y) L =
      coefficientEulerCharacteristic Y.hom L := by
  rw [coefficientEulerCharacteristic_eq_sum Y.hom L (numericalDimension Y+1)]
  · unfold coherentEuler
    apply Finset.sum_congr rfl
    intro i _
    rw [dimension_coefficient]
  intro i hi
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have : Subsingleton (sheafGroup Y.hom L i) := above_dimension (X := Y) l i hi
  exact (coefficientEquiv Y.hom L i).surjective.subsingleton

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.euler_coefficient
#print axioms ACSP.Polarization.Snapper.trivial_iff_frame
#print axioms ACSP.Polarization.Snapper.vanishing_coefficient
