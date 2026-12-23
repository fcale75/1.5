import RowCech
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.External.AcyclicTensor

/-! # Concentration for the external tensor product

Apply the external-factor computation of OpenAI's abelian moduli library
to each row. In the one potentially nonzero row, tensoring over the field
is exact. No vanishing in degree zero of either factor is presupposed.
-/
namespace ACSP.Polarization.SingleRow
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open Zariski.Cohomology Zariski.CohomologyFunctor.ZariskiCohomology
open Cech.SheafTermCohomology.IntrinsicCech
noncomputable section
universe u
set_option maxHeartbeats 4000000
variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
    (sq : IsPullback a b f g) (L : Line.Bundles.LineBundle X) (N : Line.Bundles.LineBundle Y)
    {ι : Type u} [Finite ι] (V : ι → X.Opens)
    (hV : iSup V = ⊤) (av : ∀ i, IsAffineOpen (V i))
    (fv : ∀ i, Nonempty ((Scheme.Modules.pullback (V i).ι).obj L.sheaf ≅
      Line.Bundles.structureModule (V i).toScheme))
    {κ : Type u} [Finite κ] (U : κ → Y.Opens) (hU : iSup U = ⊤)
    (au : ∀ i, IsAffineOpen (U i))
    (fu : ∀ i, Nonempty ((Scheme.Modules.pullback (U i).ι).obj N.sheaf ≅
      Line.Bundles.structureModule (U i).toScheme))

def concentrated {Z : Scheme.{u}} (M : Z.Modules) (q : ℕ) :=
  ∀ r, r ≠ q → Subsingleton (ZariskiCohomology.H M r)

include sq hV av fv hU au fu in
theorem tensor_cover (q t : ℕ) (hl : concentrated L.sheaf q) (hn : concentrated N.sheaf t) :
    concentrated ((L.pullback a).tensor (N.pullback b)).sheaf (q+t) := by
  intro n ne
  let : Field Γ(Spec (.of k), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)).toField
  let E := UnderlyingAdditiveSheafExactness.ModuleSheaf.sheaf
    ((L.pullback a).tensor (N.pullback b)).sheaf
  let W := fun i => b ⁻¹ᵁ U i
  have cover : iSup W = ⊤ := Affine.PushforwardZariskiComparison.inverseImageOpens_iSup_eq_top b U hU
  have row (p r : ℕ) (other : r ≠ q) (i : Fin (p+1) → κ) :
      Subsingleton (CategoryTheory.Sheaf.H (IntrinsicCech.SheafTerms.cechTermFactor E W p i) r) :=
    HilbertConstruction.Field.ExternalCechFactorVanishing.fieldExternal_cechTermFactor_cohomology_vanish
      sq L N V hV av fv U au fu p i r (hl r other)
  let B := (coefficientCohomologyFunctor f.appTop.hom q).obj L.sheaf
  let T := tensorRight B ⋙ HilbertConstruction.Module.ProductForget.moduleForget Γ(Spec (.of k), ⊤)
  let : Module.Flat Γ(Spec (.of k), ⊤) B := inferInstance
  let e := HilbertConstruction.Field.ExternalAllCechTensor.fieldExternalFactorAllCechTensorIso
    sq L N V hV av fv U au fu q
  rcases lt_trichotomy n q with lt | eq | gt
  · exact cech_below E W cover q row n lt
  · subst n
    have z := hn 0 (by omega)
    have sn := (ZariskiCohomology.hZeroEquivGlobalSections N.sheaf).toEquiv.subsingleton_congr.mp z
    apply cech_first E W cover q (fun p r hr => row p r hr.ne)
    apply cechCohomology_firstDifferential_injective
    apply CechTuple.Isomorphism.additiveCochain_firstDifferential_injective_of_iso e
    exact Cech.FirstDifferentialInjectivity.coefficientCech_tensorRight_firstDifferential_injective
      g.appTop.hom N.sheaf U hU sn B
  · obtain ⟨p,ep⟩ : ∃ p, n = q+p+1 := ⟨n-q-1,by omega⟩
    subst n
    have : N.sheaf.IsQuasicoherent := N.isQuasicoherent
    let : PreservesFiniteColimits (tensorRight B) :=
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
    let : PreservesFiniteColimits T := comp_preservesFiniteColimits _ _
    let C := Intrinsic.CoefficientCechComplex.coefficientCechComplex g.appTop.hom N.sheaf U
    have z : IsZero ((coefficientCohomologyFunctor g.appTop.hom (p+1)).obj N.sheaf) := by
      let : Subsingleton ((coefficientCohomologyFunctor g.appTop.hom (p+1)).obj N.sheaf) :=
        hn _ (by omega)
      exact ModuleCat.isZero_of_subsingleton _
    have zC : IsZero (C.homology (p+1)) :=
      (CoefficientCech.ZariskiLinearity.coefficientCechZariskiModuleIso
        g.appTop.hom N.sheaf U hU au p).isZero_iff.mpr z
    apply cech_above E W cover q row p
    apply (HomologicalComplex.homologyMapIso e (p+1)).isZero_iff.mp
    exact ((C.sc (p+1)).mapHomologyIso T).symm.isZero_iff.mp (T.map_isZero zC)

end
end ACSP.Polarization.SingleRow
#print axioms ACSP.Polarization.SingleRow.tensor_cover
