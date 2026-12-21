import ACSP.ThetaCompatiblePairs

/-! # The effect of multiplying a theta lift by a central element -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace ThetaLinearization
variable {k T K V J : Type} [Field k] [Group T] [Group K] [Group V] [Group J]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {C : ThetaExtension k T K} {C' : ThetaExtension k V J}
    (A : ThetaLinearization p L C) (B : ThetaLinearization p P C')

theorem adjust (h : V) (c : kˣ)
    (r : LiftSquare f a α (scalarMap p P c.val ≫ B.lift h)) :
    LiftSquare f a α (B.lift (h * C'.scalar c)) := by
  rw [B.lift_product]
  have aux (s : X ⟶ X) (e : s = 𝟙 X) (b : P ⟶ (pushforward s).obj P)
      (hb : (e ▸ b) = scalarTheta P p c.val)
      (m : X ⟶ X) (eq : B.translate h ≫ s = m) :
      LiftSquare f a α (overComp eq b (B.lift h)) := by
    subst s
    have id := (LiftSquare.over_iff (Category.comp_id (B.translate h))
      (Category.id_comp (B.translate h))).mp (LiftSquare.identity (a := B.lift h))
    rw [overComp_id] at id
    have em := eq.symm.trans (Category.comp_id (B.translate h))
    revert eq
    rw [em]
    intro eq
    rw [show b = scalarTheta P p c.val from hb,scalarTheta,overComp,Category.assoc]
    change LiftSquare f a α (scalarMap p P c.val ≫ overComp (Category.comp_id _) ((pushforwardId X).inv.app P) (B.lift h))
    rw [id]
    exact r
  exact aux _ (B.fixed c) _ (B.central c) _ _

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

