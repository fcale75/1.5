import ACSP.ThetaFirstComposition
import ACSP.OddThetaAction

/-! # The representation on a single odd level from lifts on the bundle

The data on the bundle are the translations, their lifts, and the
multiplication and central scalar identities. The action on cohomology
and its central character follow from these identities.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}

set_option maxHeartbeats 800000

variable {k T K : Type} [Field k] [Group T] [Group K]
    {q : Y ⟶ Spec (CommRingCat.of k)} {C : ThetaExtension k T K}

structure ThetaLinearization (q : Y ⟶ Spec (CommRingCat.of k)) (L : Y.Modules)
    (C : ThetaExtension k T K) where
  translate : T → (Y ⟶ Y)
  iso : ∀ g, IsIso (translate g)
  over : ∀ g, translate g ≫ q = q
  lift : ∀ g, L ⟶ (Scheme.Modules.pushforward (translate g)).obj L
  invertible : ∀ g, IsIso (lift g)
  comp : ∀ g h, translate (g*h) = translate g ≫ translate h
  multiply : ∀ g h, (comp g h ▸ lift (g*h)) = composeTheta (lift h) (lift g)
  fixed : ∀ c : kˣ, translate (C.scalar c) = 𝟙 Y
  central : ∀ c : kˣ, (fixed c ▸ lift (C.scalar c)) = scalarTheta L q c.val

namespace ThetaLinearization
variable [CharP k 2] {o : Y} {s : Y ⟶ Y}
    (B : ThetaLinearization q L C) (E : Atlas Y s o) (van : affineAcyclic L)

def operator (g : T) : Module.End k (firstCohomology q E L) :=
  let _ := B.iso g
  thetaOnFirst q E van (B.lift g) (B.over g)

theorem scalar (c : kˣ) (z : firstCohomology q E L) :
    B.operator E van (C.scalar c) z = c.val • z := by
  let _ := B.iso (C.scalar c)
  unfold operator
  rw [thetaOnFirst_congr E van _ (scalarTheta L q c.val) _ (Category.id_comp q)
    (B.fixed c) (B.central c),thetaOnFirst_scalar]

theorem one (z : firstCohomology q E L) : B.operator E van 1 z = z := by
  simpa using B.scalar E van 1 z

theorem mul (g h : T) (z : firstCohomology q E L) :
    B.operator E van (g*h) z = B.operator E van g (B.operator E van h z) := by
  let _ := B.iso g
  let _ := B.iso h
  let _ := B.iso (g*h)
  unfold operator
  rw [thetaOnFirst_comp]
  exact LinearMap.congr_fun (thetaOnFirst_congr E van _ _ _ _ (B.comp g h) (B.multiply g h)) z

variable {Z : Type} [AddCommGroup Z] [Module k Z] {W : Submodule k Z}
    (e : firstCohomology q E L ≃ₗ[k] W)

def action : T →* W ≃ₗ[k] W where
  toFun g :=
    { e.toLinearMap.comp ((B.operator E van g).comp e.symm.toLinearMap) with
      invFun z := e (B.operator E van g⁻¹ (e.symm z))
      left_inv z := by
        change e (B.operator E van g⁻¹ (e.symm (e (B.operator E van g (e.symm z))))) = z
        rw [e.symm_apply_apply,← B.mul,inv_mul_cancel,B.one,e.apply_symm_apply]
      right_inv z := by
        change e (B.operator E van g (e.symm (e (B.operator E van g⁻¹ (e.symm z))))) = z
        rw [e.symm_apply_apply,← B.mul,mul_inv_cancel,B.one,e.apply_symm_apply] }
  map_one' := by
    apply LinearEquiv.ext
    intro z
    change e (B.operator E van 1 (e.symm z)) = z
    rw [B.one,e.apply_symm_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro z
    change e (B.operator E van (g*h) (e.symm z)) =
      e (B.operator E van g (e.symm (e (B.operator E van h (e.symm z)))))
    rw [e.symm_apply_apply,B.mul]

def level (S : C.Symmetry) : OddLevel k Z where
  space := W
  T := T
  K := K
  E := C
  S := S
  ρ := B.action E van e
  scalar c z := by
    change e (B.operator E van (C.scalar c) (e.symm z)) = c.val • z
    rw [B.scalar,map_smul,e.apply_symm_apply]

theorem level_action (S : C.Symmetry) (g : T) (z : firstCohomology q E L) :
    (B.level E van e S).ρ g (e z) = e (B.operator E van g z) := by
  change e (B.operator E van g (e.symm (e z))) = _
  rw [e.symm_apply_apply]

end ThetaLinearization

end
end ACSP.Inversion.ProjectivePair.Cech

