import ACSP.PicardDiagonal
import ACSP.TranslationPullClass

/-! # Recovering the transpose action by comparing the two families

Equality on X times every point identifies two normalized classes.
Restricting in the other direction gives equality after pullback. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k A B C : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (H : Poincare X) (P : PicardSystem X.left A) (S : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
set_option maxHeartbeats 1700000

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]

include H in
theorem Poincare.transpose {b d : B} (nb : normalized P S b) (nd : normalized P S d)
    (f : X ⟶ X)
    (eq : ∀ y : pt ⟶ X, S.pairValue P b (𝟙 X) (toBase X ≫ y ≫ f) =
      S.pairValue P d (𝟙 X) (toBase X ≫ y))
    (x : pt ⟶ X) :
    P.pullClass P f.left (S.pairValue P b (toBase X ≫ x) (𝟙 X)) =
      S.pairValue P d (toBase X ≫ x) (𝟙 X) := by
  have test : S.pairValue S b p (q ≫ f) = d := by
    apply sub_eq_zero.mp
    apply H.seesaw P S
    · intro y
      rw [map_sub,pair_pull,prod.lift_fst,← Category.assoc,prod.lift_snd,
        Category.assoc,eq,pairValue,sub_self]
    rw [map_sub,pair_pull,prod.lift_fst,nb.first]
    exact sub_eq_zero.mpr nd.2.symm
  have e := congrArg (S.pullClass P (prod.lift (toBase X ≫ x) (𝟙 X)).left) test
  rw [pair_pull,prod.lift_fst,← Category.assoc,prod.lift_snd,Category.id_comp] at e
  rw [pair_pull,← Category.assoc,comp_toBase,Category.comp_id]
  exact e

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
