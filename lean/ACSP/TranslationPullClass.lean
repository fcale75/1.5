import ACSP.RepresentedPicardIndex
import ACSP.HomOfPoints

/-! # Pullback on differences of translates and on symmetric classes -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardRepresentatives
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G P : Type} [Field k] [AddCommGroup G] [AddCommGroup P]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {E : P → X.left.Modules} {invC : P →+ P} {δ : P → (G →+ P)}
    (H : PicardRepresentatives u E invC δ)
    (onto : ∀ L : X.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))
    (f : X ⟶ X) [IsMonHom f]
local notation "S" => H.system onto
local notation "pull" => PicardSystem.pullClass (S) (S)
set_option maxHeartbeats 1700000

theorem inverse_pull (a : P) :
    invC ((pull) f.left a) = (pull) f.left (invC a) := by
  have eq (b : P) : invC b = (pull) (inverseMap X) b :=
    ((S).pull_iff (S) _ _ _ |>.mpr (H.inverse b)).symm
  have commute : inverseMap X ≫ f.left = f.left ≫ inverseMap X := by
    have e : (𝟙 X)⁻¹ ≫ f = f ≫ (𝟙 X)⁻¹ := by
      rw [GrpObj.comp_inv,Category.comp_id,GrpObj.inv_comp,Category.id_comp]
    exact congrArg Over.Hom.left e
  rw [eq,eq a,← (S).pull_comp (S) (S),← (S).pull_comp (S) (S),commute]

theorem translation_pull (a : P) (x y : G) (act : u (.ofAdd x) ≫ f = u (.ofAdd y)) :
    δ ((pull) f.left a) x = (pull) f.left (δ a y) := by
  have eq (b : P) (z : G) :
      (pull) (rightTranslate (u (.ofAdd z))).left b = b + δ b z :=
    ((S).pull_iff (S) _ _ _).mpr (H.translate b z)
  have commute : (rightTranslate (u (.ofAdd x))).left ≫ f.left =
      f.left ≫ (rightTranslate (u (.ofAdd y))).left := by
    have e : rightTranslate (u (.ofAdd x)) ≫ f = f ≫ rightTranslate (u (.ofAdd y)) := by
      rw [rightTranslate,rightTranslate,mul_comp,comp_mul,Category.id_comp,Category.comp_id,
        Category.assoc,act,← Category.assoc,comp_toBase]
    exact congrArg Over.Hom.left e
  apply add_left_cancel (a := (pull) f.left a)
  rw [← eq,← map_add,← eq,← (S).pull_comp (S) (S),← (S).pull_comp (S) (S),commute]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardRepresentatives
