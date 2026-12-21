import ACSP.PicardTripleDifference

/-! # From the theorem of the cube on X³ to pullbacks along any maps

The sole geometric assertion here is injectivity of the three
restrictions together on Pic(X³). -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B D : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X]
set_option maxHeartbeats 1800000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (R : PicardSystem Z.left D)

def triple (f g h : Y ⟶ X) : Y ⟶ X ⨯ X ⨯ X :=
  prod.lift f (prod.lift g h)

variable {B₂ : Type} [AddCommGroup B₂] (S : PicardSystem (X ⨯ X).left B₂) (T : PicardSystem (X ⨯ X ⨯ X).left D)
local notation "π₁" => (prod.fst : X ⨯ X ⨯ X ⟶ X)
local notation "π₂" => (prod.snd ≫ prod.fst : X ⨯ X ⨯ X ⟶ X)
local notation "π₃" => (prod.snd ≫ prod.snd : X ⨯ X ⨯ X ⟶ X)
local notation "p₁" => (prod.fst : X ⨯ X ⟶ X)
local notation "p₂" => (prod.snd : X ⨯ X ⟶ X)

/-- A class restricting to zero on all three coordinate faces is zero. -/
def faces : Prop :=
  ∀ d : D, T.pullClass S (triple (1 : X ⨯ X ⟶ X) p₁ p₂).left d = 0 →
    T.pullClass S (triple p₁ 1 p₂).left d = 0 →
    T.pullClass S (triple p₁ p₂ 1).left d = 0 → d = 0

omit [GrpObj X] in
theorem triple_fst (f g h : Y ⟶ X) : triple f g h ≫ π₁ = f := prod.lift_fst _ _

omit [GrpObj X] in
theorem triple_mid (f g h : Y ⟶ X) : triple f g h ≫ π₂ = g := by
  rw [triple,← Category.assoc,prod.lift_snd,prod.lift_fst]

omit [GrpObj X] in
theorem triple_last (f g h : Y ⟶ X) : triple f g h ≫ π₃ = h := by
  rw [triple,← Category.assoc,prod.lift_snd,prod.lift_snd]

theorem universal_zero (cube : faces S T) (a : A) :
    P.third T a π₁ π₂ π₃ = 0 := by
  apply cube
  · rw [third_pull,triple_fst,triple_mid,triple_last,third_zero_left]
  · rw [third_pull,triple_fst,triple_mid,triple_last,third_zero_middle]
  · rw [third_pull,triple_fst,triple_mid,triple_last,third_zero_right]

theorem triple_zero (cube : faces S T) (a : A) (f g h : Y ⟶ X) :
    P.third Q a f g h = 0 := by
  have t := P.third_pull T Q a π₁ π₂ π₃ (triple f g h)
  rw [P.universal_zero S T cube,map_zero,triple_fst,triple_mid,triple_last] at t
  exact t.symm

theorem cube_law (cube : faces S T) (a : A) (f g h : Y ⟶ X) :
    P.pullClass Q (f*g*h).left a =
      P.pullClass Q (f*g).left a + P.pullClass Q (f*h).left a +
      P.pullClass Q (g*h).left a - P.pullClass Q f.left a -
      P.pullClass Q g.left a - P.pullClass Q h.left a := by
  apply sub_eq_zero.mp
  rw [← P.triple_zero Q S T cube a f g h]
  unfold third
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
