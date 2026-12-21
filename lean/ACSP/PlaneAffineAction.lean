import ACSP.EvaluationPlane

/-! # The action on lifts in the evaluation sequence -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {A : Action D R} {s u : A.Δ}
namespace Plane
variable (p : Plane A s u)

theorem product_column (g t : A.Δ) :
    (p.coeff (g*t),p.lower (g*t)) =
      (p.coeff g * p.coeff t,p.lower g * p.coeff t + p.lower t) := by
  change p.P (A.middle (g*t) p.w) = _
  rw [map_mul,LinearEquiv.mul_apply,p.column t,map_add,map_smul,map_smul,p.fixed,
    map_add,map_smul,map_smul,p.pv]
  ext <;> simp [coeff,lower,mul_comm]

def affine : A.Δ →* Aff k :=
  MonoidHom.mk' (fun g =>
    ⟨Multiplicative.ofAdd (p.lower g / p.coeff g),(Units.mk0 _ (p.coeff_ne g))⁻¹⟩)
    (by
      intro g t
      have a : p.coeff (g*t) = p.coeff g * p.coeff t := congrArg Prod.fst (p.product_column g t)
      have b : p.lower (g*t) = p.lower g * p.coeff t + p.lower t :=
        congrArg Prod.snd (p.product_column g t)
      apply aff_ext
      · rw [shift_mul]
        change p.lower (g*t) / p.coeff (g*t) = p.lower g / p.coeff g +
          ((Units.mk0 _ (p.coeff_ne g))⁻¹ : kˣ).val * (p.lower t / p.coeff t)
        rw [a,b,Units.val_inv_eq_inv_val,Units.val_mk0]
        have := p.coeff_ne g
        have := p.coeff_ne t
        field_simp
      rw [lin_mul]
      simp only [lin,Units.val_inv_eq_inv_val,Units.val_mk0,a,mul_inv])

theorem shift_affine (g : A.Δ) : shift (p.affine g) = p.lower g / p.coeff g := rfl

theorem lin_affine (g : A.Δ) : lin (p.affine g) = (p.coeff g)⁻¹ :=
  Units.val_inv_eq_inv_val _

theorem eval_lift (g : A.Δ) (t : k) :
    (p.coeff g)⁻¹ • A.middle g (p.w + t • p.v) =
      p.w + (shift (p.affine g) + lin (p.affine g)*t) • p.v := by
  rw [map_add,map_smul,p.fixed,p.column,smul_add,smul_add,inv_smul_smul₀ (p.coeff_ne g),
    p.shift_affine,p.lin_affine,div_eq_inv_mul,add_smul,smul_smul,smul_smul,add_assoc]

theorem first :
    lin (p.affine s) = -1 ∧ shift (p.affine s) = 0 := by
  obtain ⟨c,e⟩ := p.diagonal
  have a := e p.v
  rw [p.fixed,p.pv] at a
  have h : (1:k) = c * -1 := congrArg Prod.snd a
  have hc : c = -1 := by rw [mul_neg_one] at h; exact neg_eq_iff_eq_neg.mp h.symm
  rw [p.lin_affine,p.shift_affine]
  simp [coeff,lower,e,p.pw,hc]

theorem shear_action :
    lin (p.affine u) = 1 ∧ shift (p.affine u) = p.h := by
  obtain ⟨c,e⟩ := p.shear
  have a := e p.v
  rw [p.fixed,p.pv] at a
  have h : (1:k) = c * (1 + p.h*0) := congrArg Prod.snd a
  have hc : c = 1 := by simpa using h.symm
  rw [p.lin_affine,p.shift_affine]
  simp [coeff,lower,e,p.pw,hc]

theorem second :
    lin (p.affine (u*s)) = -1 ∧ shift (p.affine (u*s)) = p.h := by
  rw [map_mul,lin_mul,shift_mul,p.first.1,p.first.2,p.shear_action.1,p.shear_action.2]
  simp

end Plane
end
end ACSP.Arithmetic.Dihedral
