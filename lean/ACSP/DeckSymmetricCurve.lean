import ACSP.DeckCurveZeros
import ACSP.OddSymmetricPull
import ACSP.LocalProductValue

/-! # The symmetric bundle of degree one and the dual point x -/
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

omit [CharP k 2] [IsAlgClosed k] in
theorem sectionModel.iso {L M : C.left.Modules} {m : ℕ} (i : L ≅ M)
    (h : sectionModel c M m) : sectionModel c L m := by
  obtain ⟨e,he⟩ := h
  let t := LinearEquiv.ofBijective (onSections C.hom i.hom ⊤)
    (ConcreteCategory.bijective_of_isIso (i.hom.app ⊤))
  refine ⟨t.trans e,fun z x => ?_⟩
  exact (he (t z) x).trans (not_congr (generates_iff i.hom
    (fun _ _ => ConcreteCategory.bijective_of_isIso _) _ z))

variable [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left] [IsCommMonObj C]
    {H : Type} [AddCommGroup H] {R : H → C.left.Modules}
    {invC : H →+ H} {δ : H → (Points k →+ H)}
    (a : H) (reps : PicardRepresentatives c R invC δ)
    (V : PicardValues (X := C) (R a) H)
    (values : ∀ f : C ⟶ C, Nonempty ((Scheme.Modules.pullback f.left).obj (R a) ≅ R (V.value f)))

include reps values in
theorem curveValues_of_powers (symm : invC a = a)
    (models : ∀ n : ℕ, 0 < n → sectionModel c (R (n • a)) n) :
    curveValues c (fun x => R (δ a x)) := by
  apply curveValues_of_zeros c (R a) _ (reps.line a) (fun x => reps.line (δ a x)) _ V
  · intro p n inst odd
    have s := reps.inverse a
    rw [symm] at s
    obtain ⟨i⟩ := V.symmetric_pull reps.faithful values s (p^n)
    rw [sq,← pow_add] at i
    exact sectionModel.iso c i (models _ (pow_pos odd.pos _))
  · intro x
    let I := Scheme.Modules.pullbackId C.left
    obtain ⟨T⟩ := reps.add (𝟙 C.left) a (δ a x)
    exact ⟨T.transport (I.app _).symm (I.app _).symm (I.app _ ≪≫ (reps.translate a x).some.symm)⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
