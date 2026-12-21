import ACSP.DeckTranslationSquare
import ACSP.OddCubeTranslations

/-! # Pullback under multiplication and the translation by a division point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

theorem diagonal (over : f ≫ p = p) (b : L ⟶ (pushforward f).obj M) (c : k) :
    LiftSquare f b (scalarTheta L p c) (scalarTheta M p c) := by
  have id := (LiftSquare.over_iff (Category.comp_id f) (Category.id_comp f)).mp
    (LiftSquare.identity (a := b))
  rw [overComp_id] at id
  have h : overComp (Category.comp_id f) (scalarTheta L p c) b = scalarMap p L c ≫ b := by
    rw [scalarTheta,overComp,Category.assoc]
    exact congrArg (fun x => scalarMap p L c ≫ x) id
  rw [LiftSquare.over_iff (Category.comp_id f) (Category.id_comp f),h,scalarTheta,scale over,
    overComp_id]

open MonObj OddCohomology
variable {G : Type} [AddCommGroup G] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [IsCommMonObj A]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))

def translate (z : G) := (rightTranslate (u (.ofAdd z))).left

theorem move_times (z : G) (j : OddIndex) :
    translate u z ≫ times A j = times A j ≫ translate u (j.n • z) := by
  change (rightTranslate (u (.ofAdd z)) ≫ (𝟙 A)^j.n).left =
    (((𝟙 A)^j.n) ≫ rightTranslate (u (.ofAdd (j.n • z)))).left
  rw [comp_pow,Category.comp_id,rightTranslate,rightTranslate,mul_pow,comp_mul,
    Category.comp_id,← Category.assoc,comp_toBase,ofAdd_nsmul,map_pow,comp_pow]

theorem fixed {z : G} {j : OddIndex} (hz : j.n • z = 0) :
    translate u z ≫ times A j = times A j := by
  rw [move_times,hz]
  have h : translate u 0 = 𝟙 A.left := by
    rw [translate,ofAdd_zero,map_one,translate_one]
    rfl
  rw [h,Category.comp_id]

omit [IsCommMonObj A] in
theorem power_move {j : OddIndex} (z : PointGroup G j) (n : ℕ) :
    (motions u j).move (z^n) = translate u (n • z.toAdd.val) := by
  change translate u ((z^n).toAdd.val) = _
  rw [toAdd_pow]
  rfl

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
