import ACSP.ThetaComparisonPairing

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

theorem trivialAt.equal_classes (c : C) (x : T ⟶ X)
    (h : trivialAt (R.rep c) x) (ψ : X ⟶ Y) :
    Q.pullClass V (ι x).left (R.pullClass Q (prod.map (𝟙 X) ψ).left c) =
      Q.pullClass V (ι (1 : T ⟶ X)).left (R.pullClass Q (prod.map (𝟙 X) ψ).left c) := by
  have eq (m : T ⟶ X) :
      (ι m) ≫ prod.map (𝟙 X) ψ = prod.lift (ρ ≫ m) (π ≫ ψ) := by
    apply prod.hom_ext <;> simp
  rw [← R.pull_comp Q V,← R.pull_comp Q V,← Over.comp_left,← Over.comp_left,
    eq,eq,comp_one]
  obtain ⟨i⟩ := h.pull ρ (π ≫ ψ)
  apply V.faithful
  exact ⟨(R.comparison V _ c).symm ≪≫ i ≪≫ R.comparison V _ c⟩

variable [IsCommMonObj X]

theorem comparison_slice (a b d : A) (x : T ⟶ X) :
    Q.pullClass V (ι x).left
      (P.pullClass Q (p * q).left b + P.pullClass Q (p).left (a-b) -
       P.pullClass Q (q).left d) =
    P.pullClass V (π * (ρ ≫ x)).left b +
      U.pullClass V (ρ).left (P.pullClass U x.left (a-b)) -
      P.pullClass V (π).left d := by
  rw [map_sub,map_add,← P.pull_comp Q V,← P.pull_comp Q V,← P.pull_comp Q V,
    ← P.pull_comp U V,← Over.comp_left,← Over.comp_left,← Over.comp_left,← Over.comp_left,
    comp_mul,prod.lift_fst,prod.lift_snd,_root_.mul_comm (ρ ≫ x)]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
