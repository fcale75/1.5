import ACSP.DihedralFirstComposition
import ACSP.ThetaBundleExtension

/-! # The action of the bundle group on first cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech.Motions.Pair
open AlgebraicGeometry CategoryTheory Scheme.Modules FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {k K V : Type} [Field k] [Group K] [AddCommGroup V] [Module k V]
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}
    {D : Motions p K} (e : V ≃ₗ[k] sheafGroup p L 1)

def onFirst (g : Pair D L) : V →ₗ[k] V :=
  e.symm.toLinearMap.comp ((linear g.over g.lift).comp e.toLinearMap)

theorem onFirst_apply (g : Pair D L) (x : V) :
    e (onFirst e g x) = linear g.over g.lift (e x) :=
  e.apply_symm_apply _

theorem onFirst_one (x : V) : onFirst e (1 : Pair D L) x = x := by
  apply e.injective
  rw [onFirst_apply]
  exact linear_id (e x)

theorem onFirst_mul (g h : Pair D L) (x : V) :
    onFirst e (g*h) x = onFirst e g (onFirst e h x) := by
  apply e.injective
  rw [onFirst_apply,onFirst_apply,onFirst_apply]
  exact linear_chain h.over g.over (g*h).over rfl h.lift g.lift (e x)

def linearRepresentation {T : Type} [Group T] (u : T → V →ₗ[k] V)
    (one : ∀ x, u 1 x = x) (mul : ∀ g h x, u (g*h) x = u g (u h x)) :
    T →* V ≃ₗ[k] V where
  toFun g := {
    toLinearMap := u g
    invFun := u g⁻¹
    left_inv x := by
      change u g⁻¹ (u g x) = x
      rw [← mul,inv_mul_cancel,one]
    right_inv x := by
      change u g (u g⁻¹ x) = x
      rw [← mul,mul_inv_cancel,one] }
  map_one' := LinearEquiv.ext one
  map_mul' g h := LinearEquiv.ext (mul g h)

def firstAction : Pair D L →* V ≃ₗ[k] V :=
  linearRepresentation (onFirst e) (onFirst_one e) (onFirst_mul e)

theorem firstAction_scalar (c : kˣ) (x : V) :
    firstAction e (scalarsIn c : Pair D L) x = c.val • x := by
  apply e.injective
  change e (onFirst e (scalarsIn c : Pair D L) x) = _
  rw [onFirst_apply,_root_.map_smul]
  exact linear_vertical c.val (e x)

end
end ACSP.Inversion.ProjectivePair.Cech.Motions.Pair
