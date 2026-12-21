import ACSP.PicardInvariantDifferences

/-! # The other restriction of a normalized bundle takes values in the dual -/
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

variable {P S} {b : S.C} (norm : normalized P S.double b)
local notation "value" x => S.double.pairValue P b (toBase X ≫ x) (𝟙 X)

include norm in
theorem normalized.slice_fixed (x y : pt ⟶ X) :
    P.pullClass P (rightTranslate y).left (value x) = value x := by
  have z : S.double.pairValue P b (toBase X ≫ x) (toBase X ≫ y) = 0 := by
    rw [pairValue,← prod.comp_lift]
    exact S.double.constant P _ b
  rw [pair_pull,← Category.assoc,comp_toBase,Category.comp_id,rightTranslate,
    norm.add_second S.triple P cube,z,add_zero]

include norm in
theorem normalized.other (embed : Y →+ A) (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : pt ⟶ X, P.pullClass P (rightTranslate y).left c = c) →
      c ∈ embed.range) :
    ∃ g : G →+ Y, ∀ x, S.double.pairValue P b (toBase X ≫ v (.ofAdd x)) (𝟙 X) =
      embed (g x) := by
  have h (x : G) := onto _ (norm.slice_fixed (v (.ofAdd x)))
  choose g hg using h
  refine ⟨AddMonoidHom.mk' g (fun x y => inj ?_),fun x => (hg x).symm⟩
  rw [map_add embed,hg,hg,hg,ofAdd_add,map_mul,comp_mul,norm.add_first S.triple P cube]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
