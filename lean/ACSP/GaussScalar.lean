import ACSP.GaussConjugation

/-! # A common Gauss scalar for all matrix coefficients -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable {χ : D →+ Additive kˣ} {y z : Dˣ}

variable [IsUltrametricDist D]

theorem shellSum_scalar [IsAlgClosed k] [FiniteDimensional k E] [Nontrivial E]
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (hz : Resolves χ τ z δ) (S : UnitReps D δ)
    (cyc : ∀ a b : D, χ (a*b) = χ (b*a)) :
    ∃ c : k, ∀ x, shellSum χ τ S z x = c • x := by
  let T := shellSum χ τ S z
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  have st : Stable τ (T.eigenspace c) := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff,← shellSum_commutes hz S cyc,
      Module.End.mem_eigenspace_iff.mp hx,map_smul]
  have top := irr _ st hc
  exact ⟨c,fun x => Module.End.mem_eigenspace_iff.mp (by rw [top]; trivial)⟩

theorem shellSum_compare {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    (h : Resolves χ τ z δ) (t : Resolves χ τ z ε) (x : E) :
    (Fintype.card T.I : k) • shellSum χ τ S z x =
      (Fintype.card S.I : k) • shellSum χ τ T z x := by
  have a : Resolves χ τ z (max δ ε) := by
    rcases le_total δ ε with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    shellSum_coefficient,shellSum_coefficient,sub_eq_zero]
  exact unitSum_compare S T a.ker a.pair _ l

omit [IsUltrametricDist D] in
theorem UnitReps.card_ne [CharZero k] (S : UnitReps D δ) :
    (Fintype.card S.I : k) ≠ 0 := by
  obtain ⟨i,_⟩ := S.cover 1 norm_one
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'

omit [IsUltrametricDist D] in
theorem Resolves.same (h : Resolves χ τ z δ) (same : ‖y.val‖ = ‖z.val‖) :
    Resolves χ τ y δ :=
  ⟨h.pos,h.le,h.ker,fun w hw => h.triv _ (by rwa [← same])⟩

theorem shellSum_transfer [CharZero k] {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    (h : Resolves χ τ z δ) (t : Resolves χ τ y ε) (same : ‖y.val‖ = ‖z.val‖)
    {c : k} (sc : ∀ x, shellSum χ τ S z x = ((Fintype.card S.I : k) * c) • x)
    (x : E) : shellSum χ τ T y x = ((Fintype.card T.I : k) * c) • x := by
  rw [shellSum_change (t.same same.symm) T same]
  have cmp := shellSum_compare S T h (t.same same.symm) x
  rw [sc,mul_smul,smul_comm] at cmp
  rw [mul_smul]
  exact (smul_right_injective E (S.card_ne (k := k)) cmp).symm

end
end ACSP.OddDivision
