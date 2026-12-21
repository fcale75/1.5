import ACSP.ThetaBundleCenter

/-! # The kernel on a proper integral variety is the group of nonzero constants -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}

set_option maxHeartbeats 800000
namespace Motions
variable {D : Motions p K}

namespace Pair

variable {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne L)

theorem heq_lift {g h : Pair D L} (e : g = h) : HEq g.lift h.lift := by subst h; rfl

include rat free in
theorem scalars_injective : Function.Injective (scalarsIn : kˣ →* Pair D L) := by
  intro c d eq
  have h : scalarsIn (c*d⁻¹) = (1 : Pair D L) := by rw [map_mul,map_inv,eq,mul_inv_cancel]
  have aux := heq_lift h
  change HEq (scalarMap p L (c*d⁻¹).val ≫ (pushforwardId X).inv.app L)
    ((pushforwardId X).inv.app L) at aux
  have e := eq_of_heq aux
  apply mul_inv_eq_one.mp
  apply Units.ext
  apply LiftSquare.scalar_faithful rat free
  apply (cancel_mono ((pushforwardId X).inv.app L)).mp
  rw [e,Category.id_comp]

include rat free in
theorem kernel [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] (g : Pair D L) :
    projection g = 1 ↔ ∃ c, scalarsIn c = g := by
  constructor
  · rintro h
    obtain ⟨x,t,e,a,ha⟩ := g
    change x = 1 at h
    subst x
    have et : t = 𝟙 X := e.trans D.one
    subst et
    obtain ⟨c,hc⟩ := constant_endomorphism rat free (a ≫ (pushforwardId X).hom.app L)
    have nz : c ≠ 0 := by
      intro h0
      rw [h0,PointImage.scalar_zero] at hc
      have zero : 𝟙 L = 0 := by
        let m := a ≫ (pushforwardId X).hom.app L
        have hz : m = 0 := hc
        have : IsIso m := by unfold m; infer_instance
        rw [← IsIso.hom_inv_id m]
        exact (congrArg (fun b => b ≫ inv m) hz).trans CategoryTheory.Limits.zero_comp
      exact zero_ne_one (LiftSquare.scalar_faithful rat free
        ((PointImage.scalar_zero p L).trans zero.symm))
    refine ⟨Units.mk0 c nz,?_⟩
    apply mk_eq
    change scalarMap p L c ≫ (pushforwardId X).inv.app L = a
    rw [← hc,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  · rintro ⟨c,rfl⟩
    rfl

end Pair
end Motions

end
end ACSP.Inversion.ProjectivePair.Cech
