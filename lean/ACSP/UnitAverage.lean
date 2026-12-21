import ACSP.UnitFourierSupport

/-! # Independence of the finite averages from the radius and representatives -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

variable [IsUltrametricDist D]
theorem UnitReps.permute_right (S : UnitReps D δ) (d : Dˣ) (hd : ‖d.val‖ = 1) :
    ∃ p : Equiv.Perm S.I, ∀ i, ‖(S.rep i * d).val - (S.rep (p i)).val‖ < δ := by
  choose f hf using fun i => S.cover (S.rep i * d) (by rw [Units.val_mul,norm_mul,hd,S.norm,one_mul])
  have inj : Function.Injective f := by
    intro i j eq
    have a := hf i
    rw [eq] at a
    have h := (norm_add_le_max _ _).trans_lt (max_lt a
      (show ‖(S.rep (f j)).val - (S.rep j * d).val‖ < δ by rw [norm_sub_rev]; exact hf j))
    rw [sub_add_sub_cancel,Units.val_mul,Units.val_mul,← sub_mul,norm_mul,hd,mul_one] at h
    exact S.sep i j h
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩


theorem UnitReps.compare {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    {k : Type} [Field k] (f : Dˣ → k)
    (const : ∀ a b : Dˣ, ‖b.val‖ = 1 → ‖a.val-b.val‖ < max δ ε → f a = f b) :
    (Fintype.card T.I : k) * (∑ i, f (S.rep i)) =
      (Fintype.card S.I : k) * (∑ j, f (T.rep j)) := by
  have left (j) : ∑ i, f (S.rep i * T.rep j) = ∑ i, f (S.rep i) := by
    obtain ⟨p,hp⟩ := S.permute_right _ (T.norm j)
    exact Fintype.sum_equiv p _ _ fun i => const _ _ (S.norm _) ((hp i).trans_le (le_max_left _ _))
  have right (i) : ∑ j, f (S.rep i * T.rep j) = ∑ j, f (T.rep j) := by
    obtain ⟨p,hp⟩ := T.permute _ (S.norm i)
    exact Fintype.sum_equiv p _ _ fun j => const _ _ (T.norm _) ((hp j).trans_le (le_max_right _ _))
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => f (S.rep i * T.rep j))
  simpa only [left,right,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using e

variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E} {χ : D →+ Additive kˣ} {y : D}

theorem unitSum_compare {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    (ker : ∀ u : Dˣ, ‖u.val-1‖ < max δ ε → τ u = 1)
    (triv : ∀ w : D, ‖w‖ < max δ ε → χ (w*y) = 0) (x : E) (l : E →ₗ[k] k) :
    (Fintype.card T.I : k) * unitSum χ τ x l S y =
      (Fintype.card S.I : k) * unitSum χ τ x l T y := by
  apply S.compare T (fun u => (χ (u.val*y)).toMul.val * l (τ u x))
  intro a b hb near
  have h := triv _ near
  rw [sub_mul,map_sub,sub_eq_zero] at h
  have eq : τ a = τ b := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    apply ker
    rw [Units.val_mul,show a.val * (b⁻¹).val - 1 = (a.val-b.val) * (b⁻¹).val by
      rw [sub_mul,Units.mul_inv],norm_mul,Units.val_inv_eq_inv_val,norm_inv,hb,inv_one,mul_one]
    exact near
  rw [h,eq]

end
end ACSP.OddDivision
