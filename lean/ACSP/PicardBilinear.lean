import ACSP.PicardPrimitive

/-! # A normalized class on X × X is additive in each argument

On X³ the discrepancy restricts to zero on all three faces. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k A B C D : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (H : Poincare X) (P : PicardSystem X.left A) (S : PicardSystem (X ⨯ X).left B)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)
set_option maxHeartbeats 1700000

variable (T : PicardSystem (X ⨯ X ⨯ X).left D) (R : PicardSystem Y.left C)
    (b : B)

def pairValue (b : B) (f g : Y ⟶ X) : C :=
  S.pullClass R (prod.lift f g).left b

def normalized (b : B) : Prop :=
  S.pairValue P b (𝟙 X) 1 = 0 ∧ S.pairValue P b 1 (𝟙 X) = 0

variable {Z : Over (Spec (CommRingCat.of k))} {L : Type} [AddCommGroup L]
    (V : PicardSystem Z.left L)

omit [GrpObj X] in
theorem pair_pull (f g : Y ⟶ X) (u : Z ⟶ Y) :
    R.pullClass V u.left (S.pairValue R b f g) = S.pairValue V b (u ≫ f) (u ≫ g) := by
  rw [pairValue,← S.pull_comp R V,← Over.comp_left,prod.comp_lift]
  rfl

variable {P S b}
theorem normalized.first (h : normalized P S b) (g : Y ⟶ X) :
    S.pairValue R b 1 g = 0 := by
  simpa only [h.2,map_zero,comp_one,Category.comp_id] using
    (S.pair_pull P b R 1 (𝟙 X) g).symm

theorem normalized.second (h : normalized P S b) (g : Y ⟶ X) :
    S.pairValue R b g 1 = 0 := by
  simpa only [h.1,map_zero,comp_one,Category.comp_id] using
    (S.pair_pull P b R (𝟙 X) 1 g).symm

local notation "x₁" => (prod.fst : X ⨯ X ⨯ X ⟶ X)
local notation "x₂" => (prod.snd ≫ prod.fst : X ⨯ X ⨯ X ⟶ X)
local notation "x₃" => (prod.snd ≫ prod.snd : X ⨯ X ⨯ X ⟶ X)
variable (cube : faces S T)
include cube in
theorem normalized.add_first (h : normalized P S b) (f g j : Y ⟶ X) :
    S.pairValue R b (f*g) j = S.pairValue R b f j + S.pairValue R b g j := by
  have eq : S.pairValue T b (x₁*x₂) x₃ - (S.pairValue T b x₁ x₃ + S.pairValue T b x₂ x₃) = 0 := by
    apply cube <;>
      simp only [map_sub,map_add,pair_pull,comp_mul,triple_fst,triple_mid,triple_last,
        _root_.one_mul,_root_.mul_one,h.first,h.second,zero_add,add_zero,sub_self]
  have e := congrArg (T.pullClass R (triple f g j).left) eq
  simpa only [map_sub,map_add,map_zero,pair_pull,comp_mul,triple_fst,triple_mid,triple_last,
    sub_eq_zero] using e

include cube in
theorem normalized.add_second (h : normalized P S b) (f g j : Y ⟶ X) :
    S.pairValue R b f (g*j) = S.pairValue R b f g + S.pairValue R b f j := by
  have eq : S.pairValue T b x₁ (x₂*x₃) - (S.pairValue T b x₁ x₂ + S.pairValue T b x₁ x₃) = 0 := by
    apply cube <;>
      simp only [map_sub,map_add,pair_pull,comp_mul,triple_fst,triple_mid,triple_last,
        _root_.one_mul,_root_.mul_one,h.first,h.second,zero_add,add_zero,sub_self]
  have e := congrArg (T.pullClass R (triple f g j).left) eq
  simpa only [map_sub,map_add,map_zero,pair_pull,comp_mul,triple_fst,triple_mid,triple_last,
    sub_eq_zero] using e

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
