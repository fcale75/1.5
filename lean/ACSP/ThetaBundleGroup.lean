import ACSP.ThetaBundlePairs

/-! # The group law on the lifts of translations -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}

set_option maxHeartbeats 800000
namespace Motions
variable {D : Motions p K}

namespace Pair

instance instMonoid : Monoid (Pair D L) where
  one_mul g := product_eq _ _ _ (one_mul g.x) (Category.id_comp g.t) (overComp_id g.lift)
  mul_one g := by
    apply product_eq _ _ _ (mul_one g.x) (Category.comp_id g.t)
    have e := (LiftSquare.over_iff (Category.comp_id g.t) (Category.id_comp g.t)).mp
      (LiftSquare.identity (a := g.lift))
    exact e.trans (overComp_id _)
  mul_assoc g h j := by
    symm
    apply product_eq _ _ _ (mul_assoc g.x h.x j.x).symm (Category.assoc g.t h.t j.t).symm
    exact overComp_assoc rfl rfl (Category.assoc g.t h.t j.t).symm rfl j.lift h.lift g.lift

theorem right_inverse (g : Pair D L) : ∃ h : Pair D L, g*h = 1 := by
  let t := D.move g.x⁻¹
  have eq : g.t ≫ t = 𝟙 X := by
    rw [g.eq,← D.mul,mul_inv_cancel,D.one]
  let m := (pushforward t).map g.lift ≫ (combineImages t eq).hom.app L
  have : IsIso m := by
    have := g.invertible
    unfold m
    infer_instance
  let b : L ⟶ (pushforward t).obj L := (pushforwardId X).inv.app L ≫ inv m
  refine ⟨⟨g.x⁻¹,t,rfl,b,by unfold b; infer_instance⟩,?_⟩
  apply product_eq _ _ _ (mul_inv_cancel g.x) eq
  change ((pushforwardId X).inv.app L ≫ inv m) ≫ m = (pushforwardId X).inv.app L
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

instance instGroup : Group (Pair D L) where
  inv g := (right_inverse g).choose
  inv_mul_cancel g := by
    let h := (right_inverse g).choose
    have e : g*h = 1 := (right_inverse g).choose_spec
    obtain ⟨j,hj⟩ := right_inverse h
    change h*g = 1
    have r : g = j := by rw [← mul_one g,← hj,← mul_assoc,e,one_mul]
    rw [r,hj]

def projection : Pair D L →* K where
  toFun g := g.x
  map_one' := rfl
  map_mul' _ _ := rfl

end Pair
end Motions

end
end ACSP.Inversion.ProjectivePair.Cech
