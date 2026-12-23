import ACSP.PicardRectangle

/-! # The two restrictions of the family defined by addition -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Z : Over (Spec (CommRingCat.of k))} {C M N : Type}
    [AddCommGroup C] [AddCommGroup M] [AddCommGroup N]
    (R : PicardSystem Z.left C)
    (U : PicardSystem (X ⨯ Z).left M) (V : PicardSystem (Y ⨯ Z).left N)

variable (g : Z ⟶ X)

def mixed (P : PicardSystem X.left A) (h : A) : M :=
  let p := (prod.fst : X ⨯ Z ⟶ X)
  let q := (prod.snd : X ⨯ Z ⟶ Z)
  P.pullClass U (p * (q ≫ g)).left h - P.pullClass U p.left h

theorem mixed_row (P : PicardSystem X.left A) (h : A) (z : pt ⟶ Z) :
    U.pullClass P (row X z).left (mixed U g P h) =
      P.pullClass P (rightTranslate (z ≫ g)).left h - h := by
  simp only [mixed,map_sub,← P.pull_comp U P,← Over.comp_left,comp_mul,row,
    prod.lift_fst,← Category.assoc,prod.lift_snd,Over.id_left,P.pull_id]
  rw [Category.assoc]
  rfl

theorem mixed_column [IsCommMonObj X] (P : PicardSystem X.left A) (h : A) (x : pt ⟶ X) :
    U.pullClass R (column Z x).left (mixed U g P h) =
      P.pullClass R g.left (P.pullClass P (rightTranslate x).left h) := by
  simp only [mixed,map_sub,← P.pull_comp U R,← Over.comp_left,comp_mul,column,
    prod.lift_fst,← Category.assoc,prod.lift_snd,Category.id_comp,P.constant,sub_zero]
  rw [← P.pull_comp P R,← Over.comp_left,rightTranslate,comp_mul,Category.comp_id,
    ← Category.assoc g,comp_toBase,_root_.mul_comm]

theorem mixed_difference [IsCommMonObj X] (P : PicardSystem X.left A) (h : A) (x : pt ⟶ X) :
    U.pullClass R (column Z x).left (mixed U g P h) -
      U.pullClass R (column Z (1 : pt ⟶ X)).left (mixed U g P h) =
    P.pullClass R g.left (P.pullClass P (rightTranslate x).left h - h) := by
  rw [mixed_column,mixed_column,translate_one,Over.id_left,P.pull_id,map_sub]

end
end ACSP.Polarization
