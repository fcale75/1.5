import ACSP.ThetaTangentFibers

/-! # Comparison of the translated bundle with a family on the dual -/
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

/-- Choose a class for the restriction of the universal bundle to X × Y. -/
def dualClass : C :=
  (R.onto _ (pullback_line_class (prod.map (𝟙 X) j).left H.line)).choose

omit [GrpObj X] in
theorem dualClass_iso :
    Nonempty ((Scheme.Modules.pullback (prod.map (𝟙 X) j).left).obj H.bundle ≅
      R.rep (dualClass H R j)) :=
  (R.onto _ (pullback_line_class (prod.map (𝟙 X) j).left H.line)).choose_spec

/-- Add the fixed bundle L in the first variable. -/
def comparisonClass (a : A) : C :=
  dualClass H R j + P.pullClass R (r).left a

theorem dualClass_pull (φ : X ⟶ Y) (a : A)
    (h : Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j)) :
    ∃ d : A, R.pullClass Q (prod.map (𝟙 X) φ).left (dualClass H R j) =
      translationFamily P Q a - P.pullClass Q (q).left d := by
  obtain ⟨d,⟨v⟩⟩ := h
  let f := prod.map (𝟙 X) φ
  let g := prod.map (𝟙 X) j
  have hfg : f ≫ g = prod.map (𝟙 X) (φ ≫ j) := by
    unfold f g
    rw [prod.map_map,Category.id_comp]
  obtain ⟨u⟩ := dualClass_iso H R j
  refine ⟨d,(R.pull_iff Q _ _ _).mpr ⟨?_⟩⟩
  exact Fiber.atPoint (congrArg Over.Hom.left hfg) u
    |>.symm.trans v

theorem comparisonClass_pull (φ : X ⟶ Y) (a b : A)
    (h : Classifies H.bundle P Q (translationFamily P Q b) (φ ≫ j)) :
    ∃ d : A, R.pullClass Q (prod.map (𝟙 X) φ).left (comparisonClass H P R j a) =
      P.pullClass Q (p * q).left b + P.pullClass Q (p).left (a-b) -
        P.pullClass Q (q).left d := by
  obtain ⟨d,hd⟩ := dualClass_pull H P Q R j φ b h
  refine ⟨d,?_⟩
  rw [comparisonClass,map_add,hd,← P.pull_comp R Q,← Over.comp_left,prod.map_fst,
    Category.comp_id,translationFamily,map_sub]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
