import ACSP.ThetaComparisonClass

namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
set_option maxHeartbeats 2900000
variable {k A B C D E : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    {X Y T : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    (R : PicardSystem (X ⨯ Y).left C) (j : Y ⟶ H.parameter)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
local notation "r" => (prod.fst : X ⨯ Y ⟶ X)

/-- H(w,φ(z)) tensor E(z) is L(w+z), where H denotes the comparison
bundle on X × Y. The second factor is independent of w. -/
theorem comparison_pairing (φ : X ⟶ Y) (a : A)
    (h : Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j)) :
    ∃ d : A, Nonempty (TensorPairing
      ((Scheme.Modules.pullback (prod.map (𝟙 X) φ).left).obj
        (R.rep (comparisonClass H P R j a)))
      ((Scheme.Modules.pullback (q).left).obj (P.rep d))
      ((Scheme.Modules.pullback (p * q).left).obj (P.rep a))) := by
  obtain ⟨d,hd⟩ := comparisonClass_pull H P Q R j φ a a h
  rw [sub_self,map_zero,add_zero] at hd
  let m := (prod.map (𝟙 X) φ).left
  let c := comparisonClass H P R j a
  have eq : R.pullClass Q m c + P.pullClass Q (q).left d =
      P.pullClass Q (p * q).left a := by
    exact (congrArg (· + P.pullClass Q (q).left d) hd).trans (sub_add_cancel _ _)
  have t := Q.product (R.pullClass Q m c) (P.pullClass Q (q).left d)
  rw [eq] at t
  exact ⟨d,⟨t.transport (R.comparison Q m c) (P.comparison Q (q).left d)
    (P.comparison Q (p * q).left a).symm⟩⟩

/-- Vanishing at x is measured by comparing the two restrictions to T × Y. -/
def trivialAt (L : (X ⨯ Y).left.Modules) (x : T ⟶ X) : Prop :=
  Nonempty ((Scheme.Modules.pullback (prod.map x (𝟙 Y)).left).obj L ≅
    (Scheme.Modules.pullback (prod.map (1 : T ⟶ X) (𝟙 Y)).left).obj L)

theorem trivialAt.pull {L : (X ⨯ Y).left.Modules} {x : T ⟶ X}
    (h : trivialAt L x) {W : Over (Spec (CommRingCat.of k))} (u : W ⟶ T) (v : W ⟶ Y) :
    Nonempty ((Scheme.Modules.pullback (prod.lift (u ≫ x) v).left).obj L ≅
      (Scheme.Modules.pullback (prod.lift (1 : W ⟶ X) v).left).obj L) := by
  have a : prod.lift u v ≫ prod.map x (𝟙 Y) = prod.lift (u ≫ x) v := by
    apply prod.hom_ext <;> simp
  have b : prod.lift u v ≫ prod.map (1 : T ⟶ X) (𝟙 Y) = prod.lift (1 : W ⟶ X) v := by
    apply prod.hom_ext <;> simp [comp_one]
  obtain ⟨i⟩ := h
  exact ⟨Fiber.reindex (congrArg Over.Hom.left a) (congrArg Over.Hom.left b) i⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
