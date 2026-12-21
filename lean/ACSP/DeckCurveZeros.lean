import ACSP.ThetaGlobalAction
import ACSP.DeckCurveSections

/-! # Recognizing the action from the zero sets of sections -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Pole
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (B : C.left.Modules) (P : Points k → C.left.Modules)
set_option maxHeartbeats 2000000

def curvePoint (x : Points k) := origin (c (.ofAdd x)).left

def sectionModel (L : C.left.Modules) (m : ℕ) : Prop :=
  ∃ e : Inversion.ProjectivePair.Cech.Sections C.hom L ⊤ ≃ₗ[k] Space k m, ∀ z x,
    vanishes (e z) x ↔ ¬ GeneratesNear L (curvePoint c x) z

variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]

omit [IsAlgClosed k] [CharP k 2] in
theorem action_of_zeros (line : locallyFreeOne B) {j : OddIndex} {m : ℕ}
    (model : sectionModel c (OddCohomology.bundle B j) m) : polynomialAction c B j m := by
  obtain ⟨e,he⟩ := model
  let D := (motions c j).action identity_rat (free_bundle B line j)
  refine ⟨D.onGlobal e,D.onGlobal_scalar e,?_⟩
  intro g z x
  have pt : D.translate g (curvePoint c x) = curvePoint c (x+g.x.toAdd.val) := by
    exact congrArg (fun t => origin (Over.Hom.left t)) (motion_point c j g x)
  have hz (w : Space k m) (y : Points k) :
      vanishes w y ↔ ¬ GeneratesNear (OddCohomology.bundle B j) (curvePoint c y) (e.symm w) := by
    simpa only [e.apply_symm_apply] using he (e.symm w) y
  rw [hz,D.onGlobal_generates,pt,hz]

variable [IsCommMonObj C]

theorem curveValues_of_zeros (line : locallyFreeOne B) (dual : ∀ x, locallyFreeOne (P x))
    (T : ∀ x, Nonempty (TensorPairing B (P x)
      ((Scheme.Modules.pullback (DeckValue.translate c x)).obj B)))
    {H : Type} [AddCommGroup H] (pic : PicardValues (X := C) B H)
    (models : ∀ (p n : ℕ) [Fact p.Prime] (odd : Odd p),
      sectionModel c (OddCohomology.bundle B ⟨p^n,odd.pow⟩) (p^(n+n))) :
    curveValues c P := by
  apply curveValues_of_sections c B P line dual T (fun j => pic.invariant c j)
  intro p n inst odd
  exact action_of_zeros c B line (models p n odd)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
