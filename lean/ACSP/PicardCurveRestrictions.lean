import ACSP.PicardOtherRestriction

/-! # Polarization of a normalized bundle restricted to a pair of curve maps -/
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
    {P S} {b : S.C}

theorem normalized.curve (norm : normalized P S.double b)
    (f g : E ⟶ X) [IsMonHom f] [IsMonHom g] (x : pt ⟶ E) :
    R.pullClass R (rightTranslate x).left (S.double.pairValue R b f g) - S.double.pairValue R b f g =
    P.pullClass R f.left (S.double.pairValue P b (𝟙 X) (toBase X ≫ x ≫ g)) +
    P.pullClass R g.left (S.double.pairValue P b (toBase X ≫ x ≫ f) (𝟙 X)) := by
  have both : S.double.pairValue R b (toBase E ≫ x ≫ f) (toBase E ≫ x ≫ g) = 0 := by
    rw [pairValue,← prod.comp_lift]
    exact S.double.constant R _ b
  rw [pair_pull,pair_pull,pair_pull,rightTranslate,mul_comp,mul_comp,
    Category.id_comp,Category.id_comp,Category.assoc,Category.assoc,
    norm.add_first S.triple R cube,norm.add_second S.triple R cube,
    norm.add_second S.triple R cube,both,Category.comp_id,Category.comp_id,
    ← Category.assoc f,comp_toBase,← Category.assoc g,comp_toBase]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
