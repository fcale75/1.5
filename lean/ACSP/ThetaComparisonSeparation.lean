import ACSP.ThetaComparisonRestriction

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

variable (U : PicardSystem T.left D) (V : PicardSystem (X ⨯ T).left E)
local notation "π" => (prod.fst : X ⨯ T ⟶ X)
local notation "ρ" => (prod.snd : X ⨯ T ⟶ T)
local notation "ι" x => prod.lift (ρ ≫ x) π

variable [IsCommMonObj X]

include Q U V in
theorem trivialAt.translation (a b : A) (x : T ⟶ X)
    (h : trivialAt (R.rep (comparisonClass H P R j a)) x)
    (ψ : X ⟶ Y) (hψ : Classifies H.bundle P Q (translationFamily P Q b) (ψ ≫ j)) :
    ∃ u : D, translationDifference P V b x = U.pullClass V (ρ).left u := by
  obtain ⟨d,hd⟩ := comparisonClass_pull H P Q R j ψ a b hψ
  have eq := trivialAt.equal_classes Q R V _ x h ψ
  rw [hd,comparison_slice P Q U V,comparison_slice P Q U V,comp_one,_root_.mul_one] at eq
  refine ⟨P.pullClass U (1 : T ⟶ X).left (a-b) - P.pullClass U x.left (a-b),?_⟩
  rw [translationDifference,map_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (sub_left_inj.mp eq).trans (add_comm _ _)

include U V in
theorem trivialAt.killed [GrpObj Y] [Mono j.left] (a b : A) (x : T ⟶ X)
    (h : trivialAt (R.rep (comparisonClass H P R j a)) x)
    (ψ : X ⟶ Y) [IsMonHom ψ]
    (hψ : Classifies H.bundle P Q (translationFamily P Q b) (ψ ≫ j)) :
    x ≫ ψ = 1 :=
  (kernel_iff_difference H P Q ψ j b hψ U V x).mpr
    (trivialAt.translation H P Q R j U V a b x h ψ hψ)

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
