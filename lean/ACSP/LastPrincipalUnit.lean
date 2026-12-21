import ACSP.UnitTransversal

/-! # The last nontrivial principal unit in a smooth representation -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

structure LastUnit (τ : Dˣ →* E ≃ₗ[k] E) (d : Dˣ) : Prop where
  principal : d ∈ principalUnits D
  moves : τ d ≠ 1
  closer : ∀ u : Dˣ, ‖u.val-1‖ < ‖d.val-1‖ → τ u = 1

theorem last_unit [IsUltrametricDist D] [ProperSpace D] [FiniteDimensional k E]
    (sm : Smooth τ) (move : ∃ u ∈ principalUnits D, τ u ≠ 1) :
    ∃ d, LastUnit τ d := by
  obtain ⟨u,hu,h⟩ := move
  have cp := (compact_principal_units D).inter_right (smooth_open_kernel sm).isClosed_compl
  have ct : Continuous (fun d : Dˣ => ‖d.val-1‖) :=
    (Units.continuous_val.sub continuous_const).norm
  obtain ⟨d,⟨pd,nd⟩,small⟩ := cp.exists_isMinOn ⟨u,hu,h⟩ ct.continuousOn
  refine ⟨d,pd,nd,fun x hx => ?_⟩
  by_contra bad
  exact hx.not_ge (small (a := x) ⟨lt_trans hx pd,bad⟩)

variable {d : Dˣ}

theorem LastUnit.pos (last : LastUnit τ d) : 0 < ‖d.val-1‖ := by
  apply norm_pos_iff.mpr
  exact sub_ne_zero.mpr fun h => last.moves ((show d = 1 from Units.ext h) ▸ map_one τ)

theorem LastUnit.near (last : LastUnit τ d) {a b : Dˣ} (hb : ‖b.val‖ = 1)
    (near : ‖a.val-b.val‖ < ‖d.val-1‖) : τ a = τ b := by
  have eq : ‖(a*b⁻¹).val - 1‖ = ‖a.val-b.val‖ := by
    rw [Units.val_mul,show a.val * (b⁻¹).val - 1 = (a.val-b.val) * (b⁻¹).val by
      rw [sub_mul,Units.mul_inv],norm_mul,Units.val_inv_eq_inv_val,norm_inv,hb,inv_one,mul_one]
  have h := last.closer _ (eq.trans_lt near)
  rwa [map_mul,map_inv,mul_inv_eq_one] at h

theorem LastUnit.fixed_zero [IsUltrametricDist D] (last : LastUnit τ d)
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (x : E)
    (fix : ∀ u : Dˣ, ‖u.val-1‖ ≤ ‖d.val-1‖ → τ u x = x) : x = 0 := by
  let H := (unitBall D _ last.pos last.principal).toSubgroup
  let W := fixedSpace τ H
  have st : Stable τ W := by
    intro g y hy u hu
    have h : g⁻¹*u*g ∈ H := by
      change ‖(g⁻¹*u*g).val-1‖ ≤ ‖d.val-1‖
      rw [show (g⁻¹*u*g).val - 1 = g.val⁻¹ * (u.val-1) * g.val by
        rw [Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_sub,sub_mul,
          mul_one,inv_mul_cancel₀ g.ne_zero],norm_mul,norm_mul,norm_inv,mul_comm _ ‖g.val‖,
        ← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr g.ne_zero),one_mul]
      exact hu
    have a := congrArg (τ g) (hy _ h)
    rwa [← LinearEquiv.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel_left,map_mul,
      LinearEquiv.mul_apply] at a
  by_contra ne
  have top := irr W st ((Submodule.ne_bot_iff _).mpr ⟨x,fix,ne⟩)
  apply last.moves
  ext y
  exact (show y ∈ W from top.symm ▸ Submodule.mem_top) d (le_refl ‖d.val-1‖)

theorem LastUnit.cancel [IsUltrametricDist D] (last : LastUnit τ d)
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (S : UnitReps D δ) (fine : δ ≤ ‖d.val-1‖) (w : S.I → k)
    (near : ∀ i j, ‖(S.rep i).val - (S.rep j).val‖ ≤ ‖d.val-1‖ → w i = w j)
    (x : E) (l : E →ₗ[k] k) : ∑ i, w i * l (τ (S.rep i) x) = 0 := by
  have zero : ∑ i, w i • τ (S.rep i) x = 0 := by
    apply last.fixed_zero irr
    intro u hu
    obtain ⟨p,hp⟩ := S.permute u (small_unit (hu.trans_lt last.principal))
    rw [map_sum]
    apply Fintype.sum_equiv p
    intro i
    have diff : ‖(u * S.rep i).val - (S.rep i).val‖ ≤ ‖d.val-1‖ := by
      rw [Units.val_mul,show u.val * (S.rep i).val - (S.rep i).val =
        (u.val-1) * (S.rep i).val by rw [sub_mul,one_mul],norm_mul,S.norm,mul_one]
      exact hu
    have ne := (norm_add_le_max _ _).trans (max_le
      (show ‖(S.rep i).val - (u * S.rep i).val‖ ≤ ‖d.val-1‖ by rw [norm_sub_rev]; exact diff)
      ((hp i).le.trans fine))
    rw [sub_add_sub_cancel] at ne
    rw [map_smul,← LinearEquiv.mul_apply,← map_mul,last.near (S.norm _) ((hp i).trans_le fine),near i _ ne]
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg l zero

end
end ACSP.OddDivision
