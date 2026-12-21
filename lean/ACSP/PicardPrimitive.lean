import ACSP.PicardSeeSaw

/-! # A translation-invariant class is additive under the group law -/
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

variable (R : PicardSystem Y.left C)

def deviation (a : A) (f g : Y ⟶ X) : C :=
  P.pullClass R (f*g).left a - (P.pullClass R f.left a + P.pullClass R g.left a)

theorem pull_deviation (a : A) (f g : Y ⟶ X) :
    S.pullClass R (prod.lift f g).left (P.deviation S a p q) = P.deviation R a f g := by
  have e (m : X ⨯ X ⟶ X) : S.pullClass R (prod.lift f g).left (P.pullClass S m.left a) =
      P.pullClass R (prod.lift f g ≫ m).left a := (P.pull_comp S R m.left _ a).symm
  simp only [deviation,map_sub,map_add,e,comp_mul,prod.lift_fst,prod.lift_snd]

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]

include H S in
theorem Poincare.additive (a : A)
    (fixed : ∀ y : pt ⟶ X, P.pullClass P (rightTranslate y).left a = a)
    (f g : Y ⟶ X) :
    P.pullClass R (f*g).left a = P.pullClass R f.left a + P.pullClass R g.left a := by
  have e : P.deviation S a p q = 0 := by
    apply H.seesaw P S
    · intro y
      rw [P.pull_deviation S P,deviation,P.constant P,
        show P.pullClass P (Over.Hom.left (𝟙 X)) a = a from P.pull_id a,add_zero]
      exact sub_eq_zero.mpr (fixed y)
    rw [P.pull_deviation S P,deviation,_root_.one_mul,P.at_one,zero_add,sub_self]
  exact sub_eq_zero.mp (show P.deviation R a f g = 0 by
    rw [← P.pull_deviation S R,e,map_zero])

include H S in
theorem Poincare.negate (a : A)
    (fixed : ∀ y : pt ⟶ X, P.pullClass P (rightTranslate y).left a = a) :
    P.pullClass P (inverseMap X) a = -a := by
  have eq := H.additive P S P a fixed ((𝟙 X)⁻¹) (𝟙 X)
  rw [inv_mul_cancel,P.at_one,show P.pullClass P (Over.Hom.left (𝟙 X)) a = a from P.pull_id a] at eq
  exact eq_neg_of_add_eq_zero_left eq.symm

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
