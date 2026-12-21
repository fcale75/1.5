import ACSP.ThetaGlobalSection

/-! # The theta representation transported to a space of sections -/
namespace ACSP.Inversion.ProjectivePair.Cech.ThetaLinearization
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}
    {k T K : Type} [Field k] [Group T] [Group K]
    {q : Y ⟶ Spec (CommRingCat.of k)} {C : ThetaExtension k T K}
    (B : ThetaLinearization q L C)
set_option maxHeartbeats 1000000

variable {V : Type} [AddCommGroup V] [Module k V] (e : Sections q L ⊤ ≃ₗ[k] V)

def onGlobal : T →* V ≃ₗ[k] V where
  toFun g :=
    { e.toLinearMap.comp ((B.globalOp g).comp e.symm.toLinearMap) with
      invFun z := e (B.globalOp g⁻¹ (e.symm z))
      left_inv z := by
        change e (B.globalOp g⁻¹ (e.symm (e (B.globalOp g (e.symm z))))) = z
        rw [e.symm_apply_apply,← B.global_mul,inv_mul_cancel,B.global_one,e.apply_symm_apply]
      right_inv z := by
        change e (B.globalOp g (e.symm (e (B.globalOp g⁻¹ (e.symm z))))) = z
        rw [e.symm_apply_apply,← B.global_mul,mul_inv_cancel,B.global_one,e.apply_symm_apply] }
  map_one' := by
    apply LinearEquiv.ext
    intro z
    change e (B.globalOp 1 (e.symm z)) = z
    rw [B.global_one,e.apply_symm_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro z
    change e (B.globalOp (g*h) (e.symm z)) =
      e (B.globalOp g (e.symm (e (B.globalOp h (e.symm z)))))
    rw [e.symm_apply_apply,B.global_mul]

theorem onGlobal_scalar (a : kˣ) (z : V) :
    B.onGlobal e (C.scalar a) z = a.val • z := by
  change e (B.globalOp (C.scalar a) (e.symm z)) = _
  rw [B.global_scalar,map_smul,e.apply_symm_apply]

theorem onGlobal_generates (g : T) (z : V) (y : Y) :
    GeneratesNear L y (e.symm (B.onGlobal e g z)) ↔
      GeneratesNear L (B.translate g y) (e.symm z) := by
  change GeneratesNear L y (e.symm (e (B.globalOp g (e.symm z)))) ↔ _
  rw [e.symm_apply_apply,B.global_generates]

end
end ACSP.Inversion.ProjectivePair.Cech.ThetaLinearization
