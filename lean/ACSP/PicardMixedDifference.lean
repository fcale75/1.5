import ACSP.PicardDoubledFamilies
import ACSP.PicardFromCube

/-! # The two terms of the polarization on a pair of curve maps -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B Y : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Y] {X E : Over (Spec (CommRingCat.of k))} [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2200000
attribute [local instance] PicardProducts.c PicardProducts.a
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) (P : PicardSystem X.left A)
    (S : PicardProducts X)
local notation "cube" => S.universal.faces P S.double S.triple

variable [GrpObj E] (R : PicardSystem E.left B)
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

include S v in
theorem mixed_difference (a : A) (f g : E ⟶ X) [IsMonHom f] [IsMonHom g] (x : pt ⟶ E) :
    R.pullClass R (rightTranslate x).left (P.deviation R a f g) - P.deviation R a f g =
    P.pullClass R f.left (P.pullClass P (rightTranslate (x ≫ g)).left a - a) +
    P.pullClass R g.left (P.pullClass P (rightTranslate (x ≫ f)).left a - a) := by
  have := SquareZero.comm_of_points (M := Multiplicative G) v
  let b := P.deviation S.double a p q
  have norm : normalized P S.double b := by
    constructor <;> rw [pairValue,P.pull_deviation,deviation] <;>
      simp only [_root_.mul_one,_root_.one_mul,P.at_one,add_zero,zero_add,sub_self]
  have cross (u : E ⟶ X) (y : pt ⟶ X) :
      S.double.pairValue R b u (toBase E ≫ y) =
        P.pullClass R u.left (P.pullClass P (rightTranslate y).left a - a) := by
    have eq : u ≫ rightTranslate y = u * (toBase E ≫ y) := by
      rw [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,comp_toBase]
    unfold b
    rw [pairValue,P.pull_deviation,deviation,P.constant R,add_zero,
      map_sub,← P.pull_comp P R,← Over.comp_left,eq]
  have sym (u h : E ⟶ X) :
      S.double.pairValue R b u h = S.double.pairValue R b h u := by
    unfold pairValue b
    rw [P.pull_deviation,P.pull_deviation,deviation,deviation,mul_comm u h,add_comm]
  have both : S.double.pairValue R b (toBase E ≫ x ≫ f) (toBase E ≫ x ≫ g) = 0 := by
    rw [pairValue,← prod.comp_lift]
    exact S.double.constant R _ b
  have eq : P.deviation R a f g = S.double.pairValue R b f g := (P.pull_deviation S.double R a f g).symm
  rw [eq,pair_pull,rightTranslate,mul_comp,mul_comp,Category.id_comp,Category.id_comp,
    Category.assoc,Category.assoc,norm.add_first S.triple R cube,
    norm.add_second S.triple R cube,norm.add_second S.triple R cube,both,
    sym (toBase E ≫ x ≫ f) g,cross,cross]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
