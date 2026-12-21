import ACSP.DeckSymmetricCurve
import ACSP.CurveSectionDegrees

/-! # The character formula from the pole filtration and the coordinates x and y -/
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

variable {H : Type} [AddCommGroup H] (R : H → C.left.Modules) (a : H)

abbrev powers (n : ℕ) : Type := Inversion.ProjectivePair.Cech.Sections C.hom (R (n • a)) ⊤

variable (D : Pole.CoordinateSections k (powers (C := C) R a))
    (evaluation : ∀ n, 0 < n → ∀ x s, D.val n x s = 0 ↔
      ¬ GeneratesNear (R (n • a)) (curvePoint c x) s)

include evaluation in
theorem model_of_coordinates (n : ℕ) (pos : 0 < n) :
    sectionModel c (R (n • a)) n := by
  obtain ⟨e,r,h⟩ := D.all_degrees pos
  refine ⟨e,fun s x => ?_⟩
  rw [← evaluation n pos x s]
  cases x with
  | zero => exact h s
  | some x y g =>
    rw [r s x y g]
    rfl

variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] [IsCommMonObj C]
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (reps : PicardRepresentatives c R invC δ)
    (V : PicardValues (X := C) (R a) H)
    (values : ∀ f : C ⟶ C, Nonempty ((Scheme.Modules.pullback f.left).obj (R a) ≅ R (V.value f)))

include reps values evaluation in
theorem curveValues_of_coordinates (symm : invC a = a) :
    curveValues c (fun x => R (δ a x)) :=
  curveValues_of_powers c a reps V values symm (model_of_coordinates c R a D evaluation)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
