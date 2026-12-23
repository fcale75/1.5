import ACSP.ProperGenericFibre

/-! # A dominant endomorphism of an abelian variety is finite -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech MonObj
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
theorem finite_at_generic (f : X ⟶ X) [IsMonHom f]
    (hit : (⊤ : X.left) ∈ Set.range f.left) : IsFinite f.left := by
  have := proper_map f
  obtain ⟨x,hx⟩ := hit
  have fin : (f.left ⁻¹' {f.left x}).Finite := by rw [hx]; exact generic_preimage f
  have : Finite (f.left.fiber (f.left x)) := (f.left.fiberHomeo (f.left x)).finite_iff.mpr fin
  have hx' : f.left.QuasiFiniteAt x :=
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  let U := f.left.quasiFiniteLocus
  have : Nonempty U := ⟨⟨x,hx'⟩⟩
  have iso (a : pt ⟶ X) : IsIso (leftShift a).left := leftShift_iso _
  let C : X.left.OpenCover := Scheme.Cover.mkOfCovers (pt ⟶ X) (fun _ => U.toScheme)
    (fun a => U.ι ≫ (leftShift a).left) (translates_cover (X := X) U.ι) (fun a => by
      have := iso a
      infer_instance)
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite f.left).mpr ⟨inferInstance,?_⟩
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite) (f := f.left) C).mpr
  intro a
  change (pt ⟶ X) at a
  change LocallyQuasiFinite ((U.ι ≫ (leftShift a).left) ≫ f.left)
  rw [Category.assoc,translate_map,← Category.assoc]
  have : IsIso (leftShift (a ≫ f)).left := leftShift_iso _
  have : LocallyQuasiFinite (U.ι ≫ f.left) := by unfold U; infer_instance
  infer_instance

end
end ACSP.FiniteDegree
