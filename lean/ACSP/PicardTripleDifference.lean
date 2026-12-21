import ACSP.PicardSystem

/-! # The third difference of a pullback class

The alternating sum commutes with base change and vanishes if one
map is zero. This is the calculation on the three coordinate faces. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap OddCohomology
noncomputable section
variable {k G A B D : Type} [Field k] [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] {X Y Z : Over (Spec (CommRingCat.of k))} [GrpObj X]
set_option maxHeartbeats 1800000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (R : PicardSystem Z.left D)

omit [GrpObj X] in
theorem constant (x : pt ⟶ X) (a : A) :
    P.pullClass Q (toBase Y ≫ x).left a = 0 := by
  apply P.pull_constant Q _ (x.left (IsLocalRing.closedPoint k))
  intro y
  exact congrArg x.left (Subsingleton.elim (Y.hom y) (IsLocalRing.closedPoint k))

theorem at_one (a : A) : P.pullClass Q (1 : Y ⟶ X).left a = 0 := by
  simpa only [comp_one] using P.constant Q (1 : pt ⟶ X) a

def third (a : A) (f g h : Y ⟶ X) : B :=
  P.pullClass Q (f*g*h).left a - P.pullClass Q (f*g).left a -
  P.pullClass Q (f*h).left a - P.pullClass Q (g*h).left a +
  P.pullClass Q f.left a + P.pullClass Q g.left a + P.pullClass Q h.left a

theorem third_pull (a : A) (f g h : Y ⟶ X) (u : Z ⟶ Y) :
    Q.pullClass R u.left (P.third Q a f g h) =
      P.third R a (u ≫ f) (u ≫ g) (u ≫ h) := by
  have e (v : Y ⟶ X) :
      Q.pullClass R u.left (P.pullClass Q v.left a) = P.pullClass R (u ≫ v).left a :=
    (P.pull_comp Q R v.left u.left a).symm
  simp only [third,map_add,map_sub,e,comp_mul]

theorem third_zero_left (a : A) (g h : Y ⟶ X) : P.third Q a 1 g h = 0 := by
  simp only [third,_root_.one_mul,at_one]
  abel

theorem third_zero_middle (a : A) (f h : Y ⟶ X) : P.third Q a f 1 h = 0 := by
  simp only [third,_root_.one_mul,_root_.mul_one,at_one]
  abel

theorem third_zero_right (a : A) (f g : Y ⟶ X) : P.third Q a f g 1 = 0 := by
  simp only [third,_root_.mul_one,at_one]
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
