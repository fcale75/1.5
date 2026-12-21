import ACSP.PicardDoubledFamilies
import ACSP.PicardFromCube

/-! # The translation differences take values in the invariant classes -/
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

include S in
theorem difference_fixed (a : A) (x y : pt ⟶ X) :
    P.pullClass P (rightTranslate y).left (P.pullClass P (rightTranslate x).left a - a) =
      P.pullClass P (rightTranslate x).left a - a := by
  have e := P.translates_add S.double S.triple cube a y x
  rw [translate_mul,Over.comp_left,P.pull_comp P P] at e
  rw [map_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    rw [sub_eq_iff_eq_add.mp e]
    abel)

include S v in
theorem difference_to_dual (embed : Y →+ A) (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : pt ⟶ X, P.pullClass P (rightTranslate y).left c = c) →
      c ∈ embed.range) (a : A) :
    ∃ f : G →+ Y, ∀ x, P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a = embed (f x) := by
  let δ := P.difference S.double S.triple cube v a
  have h (x : G) : δ x ∈ embed.range :=
    onto _ (P.difference_fixed S a (v (.ofAdd x)))
  choose g hg using h
  refine ⟨AddMonoidHom.mk' g (fun x y => inj ?_),fun x => (hg x).symm⟩
  rw [hg,map_add δ,map_add embed,hg,hg]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
