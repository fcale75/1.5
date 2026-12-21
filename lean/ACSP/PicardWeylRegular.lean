import ACSP.TorusStabilizer
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Regularity for the split surface in the permutation Weyl group -/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix
noncomputable section
variable {I k F : Type} [Field F] [Field k] {t : ℕ} [Fact t.Prime]

def permuteTorus (w : I → Equiv.Perm (Fin 3)) (a : Torus F I) : Torus F I :=
  (a.1,fun i j => a.2 i (w i j))

def weylLift (F : Type) [Field F] (w : I → Equiv.Perm (Fin 3)) : GroupAt F I :=
  (1,fun i => ⟨(w i).permMatrix F,(w i)⁻¹.permMatrix F,
    by rw [← Matrix.permMatrix_mul,inv_mul_cancel,Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul,mul_inv_cancel,Matrix.permMatrix_one]⟩)

theorem weylLift_diag (w : I → Equiv.Perm (Fin 3)) (a : Torus F I) :
    weylLift F w * diag a = diag (permuteTorus w a) * weylLift F w := by
  refine Prod.ext ((one_mul a.1).trans (mul_one a.1).symm)
    (funext fun i => Units.ext (Matrix.ext fun r j => ?_))
  change ((w i).permMatrix F * (diagGL (a.2 i)).val) r j =
    ((diagGL ((permuteTorus w a).2 i)).val * (w i).permMatrix F) r j
  rw [diagGL_val,diagGL_val,mul_diagonal,diagonal_mul]
  by_cases h : j = w i r
  · subst j
    simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,permuteTorus]
  simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Ne.symm h]

theorem weylLift_normalizes (w : I → Equiv.Perm (Fin 3)) :
    weylLift F w ∈ Subgroup.normalizer
      (↑(MonoidHom.range (diag (F := F) (I := I))) : Set (GroupAt F I)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨permuteTorus w a,by rw [weylLift_diag,mul_inv_cancel_right]⟩
  rintro ⟨b,h⟩
  refine ⟨permuteTorus w⁻¹ b,?_⟩
  apply mul_left_cancel (a := weylLift F w)
  have e : permuteTorus w (permuteTorus w⁻¹ b) = b := by
    ext <;> simp [permuteTorus]
  rw [weylLift_diag,e,h,inv_mul_cancel_right]

def trivialWeylStabilizer (χ : Torus F I →* kˣ) : Prop :=
  ∀ w : I → Equiv.Perm (Fin 3), (∀ a, χ (permuteTorus w a) = χ a) → w = 1

theorem RegularCharacter.weyl {χ : Torus ℚ_[t] I →* kˣ} (reg : RegularCharacter χ) :
    trivialWeylStabilizer χ := by
  intro w fixed
  have h := reg (weylLift ℚ_[t] w) (weylLift_normalizes w)
  have stab : ∀ a b : Torus ℚ_[t] I, weylLift ℚ_[t] w * diag a = diag b * weylLift ℚ_[t] w →
      χ a = χ b := by
    intro a b e
    rw [weylLift_diag] at e
    have eq := mul_right_cancel e
    have id : permuteTorus w a = b := by
      refine Prod.ext (congrArg (fun y : GroupAt ℚ_[t] I => y.1) eq) (funext fun i => funext fun j => Units.ext ?_)
      have v := congrArg (fun x : GroupAt ℚ_[t] I => (x.2 i).val j j) eq
      simpa only [diag,MonoidHom.coe_mk,OneHom.coe_mk,diagGL_val,diagonal_apply_eq] using v
    rw [← id,fixed]
  obtain ⟨a,eq⟩ := h stab
  funext i
  apply Equiv.ext
  intro r
  change w i r = r
  by_contra ne
  have m := congrArg (fun x : GroupAt ℚ_[t] I => (x.2 i).val r (w i r)) eq
  change (diagGL (a.2 i)).val r (w i r) = (w i).permMatrix ℚ_[t] r (w i r) at m
  simp [diagGL_val,Ne.symm ne,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply] at m

end
end ACSP.Picard.Sim
