import ACSP.GaussShell

/-! # Conjugation and change of base point on a norm shell -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable {χ : D →+ Additive kˣ} {y z : Dˣ}

variable [IsUltrametricDist D]

theorem UnitReps.shell_permutation (S : UnitReps D δ) (g h : Dˣ)
    (eq : ‖g.val‖ * ‖h.val‖ = 1) :
    ∃ p : Equiv.Perm S.I, ∀ i, ‖(g * S.rep i * h).val - (S.rep (p i)).val‖ < δ := by
  have u (i) : ‖(g * S.rep i * h).val‖ = 1 := by
    rw [Units.val_mul,Units.val_mul,norm_mul,norm_mul,S.norm,mul_one,eq]
  choose f hf using fun i => S.cover _ (u i)
  have inj : Function.Injective f := by
    intro i j e
    have a := hf i
    rw [e] at a
    have b := (norm_add_le_max _ _).trans_lt (max_lt a
      (show ‖(S.rep (f j)).val - (g * S.rep j * h).val‖ < δ by rw [norm_sub_rev]; exact hf j))
    rw [sub_add_sub_cancel,Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,← sub_mul,
      ← mul_sub,norm_mul,norm_mul,mul_right_comm,eq,one_mul] at b
    exact S.sep i j b
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

theorem Resolves.translate (hz : Resolves χ τ z δ) (S : UnitReps D δ) (g h : Dˣ)
    (eq : ‖g.val‖ * ‖h.val‖ = 1) :
    ∃ p : Equiv.Perm S.I, ∀ i,
      χ (g * S.rep i * h * z).val = χ (S.rep (p i) * z).val ∧
      τ (g * S.rep i * h * z) = τ (S.rep (p i) * z) := by
  obtain ⟨p,hp⟩ := S.shell_permutation g h eq
  refine ⟨p,fun i => hz.near ?_ ?_⟩
  · rw [Units.val_mul,norm_mul,S.norm,one_mul]
  rw [Units.val_mul,Units.val_mul (S.rep _),← sub_mul,norm_mul]
  exact mul_lt_mul_of_pos_right (hp i) (norm_pos_iff.mpr z.ne_zero)

theorem shellSum_change (hz : Resolves χ τ z δ) (S : UnitReps D δ)
    (same : ‖y.val‖ = ‖z.val‖) : shellSum χ τ S y = shellSum χ τ S z := by
  obtain ⟨p,hp⟩ := hz.translate S 1 (y*z⁻¹) (by
    rw [Units.val_one,norm_one,one_mul,Units.val_mul,norm_mul,Units.val_inv_eq_inv_val,
      norm_inv,same,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero)])
  unfold shellSum
  apply Fintype.sum_equiv p
  intro i
  have e := hp i
  rw [one_mul,mul_assoc,inv_mul_cancel_right] at e
  rw [e.1,e.2]

theorem shellSum_commutes (hz : Resolves χ τ z δ) (S : UnitReps D δ)
    (cyc : ∀ a b : D, χ (a*b) = χ (b*a)) (g : Dˣ) (x : E) :
    τ g (shellSum χ τ S z x) = shellSum χ τ S z (τ g x) := by
  obtain ⟨p,hp⟩ := hz.translate S g (z*g⁻¹*z⁻¹) (by
    simp only [Units.val_mul,norm_mul,Units.val_inv_eq_inv_val,norm_inv]
    rw [mul_right_comm _ ‖g.val‖⁻¹,mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero),
      one_mul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr g.ne_zero)])
  rw [shellSum_apply,shellSum_apply,map_sum]
  apply Fintype.sum_equiv p
  intro i
  have e := hp i
  rw [mul_assoc,inv_mul_cancel_right,← mul_assoc,mul_assoc g (S.rep i) z] at e
  have a := e.1
  rw [Units.val_mul,cyc,← Units.val_mul,inv_mul_cancel_left] at a
  rw [map_smul,a,← e.2,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
    inv_mul_cancel_right]

end
end ACSP.OddDivision
