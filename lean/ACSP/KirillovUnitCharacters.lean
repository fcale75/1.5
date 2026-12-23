import ACSP.KirillovUnitBall
import ACSP.UnitTransversal

/-! # The unit indicator and its central-character twist are Kirillov functions -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

open OddDivision
variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem unit_character (sm : Smooth τ) (χ : Pˣ →* ℂˣ) (either : χ = 1 ∨ χ = M.ω) :
    ∃ y : Y, ∀ t : Pˣ, M.f y t = if ‖t.val‖ = 1 then (χ t).val else 0 := by
  classical
  obtain ⟨d,x,le,hx,triv⟩ := M.ball sm
  obtain ⟨S⟩ := unit_reps (D := P) (norm_pos_iff.mpr d.ne_zero)
  have term (t : Pˣ) (i : S.I) :
      M.f ((χ (S.rep i)).val • τ (torus (S.rep i)⁻¹ 1) x) t =
        if ‖t.val-(S.rep i).val‖ < ‖d.val‖ then (χ t).val else 0 := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,M.diag,hx]
    have e : ‖(t*(S.rep i)⁻¹).val-1‖ = ‖t.val-(S.rep i).val‖ := by
      rw [Units.val_mul,show t.val*((S.rep i)⁻¹).val-1 =
        (t.val-(S.rep i).val)*((S.rep i)⁻¹).val by rw [sub_mul,Units.mul_inv],
        norm_mul,Units.val_inv_eq_inv_val,norm_inv,S.norm,inv_one,mul_one]
    rw [e]
    split
    next near =>
      have eq : χ (t*(S.rep i)⁻¹) = 1 := by
        rcases either with rfl|rfl
        · rfl
        exact triv _ (e.trans_lt near)
      rw [map_mul,map_inv,mul_inv_eq_one] at eq
      rw [mul_one,eq]
    exact mul_zero _
  refine ⟨∑ i, (χ (S.rep i)).val • τ (torus (S.rep i)⁻¹ 1) x,fun t => ?_⟩
  rw [map_sum,Finset.sum_apply,Finset.sum_congr rfl (fun i _ => term t i)]
  split
  next unit =>
    obtain ⟨j,hj⟩ := S.cover t unit
    rw [Finset.sum_eq_single j,ite_eq_left hj]
    · intro i _ ne
      refine ite_eq_right fun hi => ne (S.sep i j ?_)
      have rev : ‖(S.rep i).val-t.val‖ < ‖d.val‖ := by rwa [norm_sub_rev]
      have a := (norm_add_le_max _ _).trans_lt (max_lt rev hj)
      rwa [sub_add_sub_cancel] at a
    simp
  next bad =>
    apply Finset.sum_eq_zero
    intro i _
    refine ite_eq_right fun hi => bad ?_
    have lt : ‖t.val-(S.rep i).val‖ < ‖(S.rep i).val‖ := (hi.trans_le le).trans_eq (S.norm i).symm
    rw [sub_eq_add_neg] at lt
    have eq := norm_eq_of_add_norm_lt_max (x := t.val) (y := -(S.rep i).val)
      (lt.trans_le (by rw [norm_neg]; exact le_max_right _ _))
    rwa [norm_neg,S.norm] at eq

end Model
end
end ACSP.ClassSet.Kirillov
