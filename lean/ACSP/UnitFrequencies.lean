import ACSP.LastPrincipalUnit

/-! # Separation of the residue classes by additive characters -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable (χ : D →+ Additive kˣ)

def frequencyBall (D : Type) [NormedDivisionRing D] [IsUltrametricDist D]
    (r : ℝ) (pos : 0 < r) : AddSubgroup D where
  carrier := {x | ‖x‖ ≤ r}
  zero_mem' := by simpa using pos.le
  add_mem' ha hb := (norm_add_le_max _ _).trans (max_le ha hb)
  neg_mem' := by intro a ha; change ‖-a‖ ≤ r; rwa [norm_neg]

variable [IsUltrametricDist D] {r : ℝ} (pos : 0 < r)

def frequency (u : D) : Multiplicative (frequencyBall D r pos) →* k where
  toFun y := (χ (u * y.toAdd.val)).toMul.val
  map_one' := by
    change (χ (u * 0)).toMul.val = 1
    rw [mul_zero,map_zero]
    rfl
  map_mul' x y := by
    change (χ (u * (x.toAdd.val + y.toAdd.val))).toMul.val = _
    rw [mul_add,map_add]
    rfl

theorem UnitReps.independent (S : UnitReps D δ) (z : D)
    (hz : χ z ≠ 0) (bound : ‖z‖ ≤ δ * r) :
    Function.Injective (fun i => frequency χ pos (S.rep i).val) := by
  intro i j eq
  by_contra ne
  let a := (S.rep i).val - (S.rep j).val
  have large : δ ≤ ‖a‖ := le_of_not_gt (fun h => ne (S.sep i j h))
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr (by intro e; exact hz (e ▸ map_zero χ))
  have p : 0 < ‖a‖ := pos_of_mul_pos_left (nz.trans_le (bound.trans
    (mul_le_mul_of_nonneg_right large pos.le))) pos.le
  have hy : a⁻¹ * z ∈ frequencyBall D r pos := by
    change ‖a⁻¹ * z‖ ≤ r
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ p]
    exact bound.trans (mul_le_mul_of_nonneg_right large pos.le)
  have h := DFunLike.congr_fun eq (Multiplicative.ofAdd ⟨_,hy⟩)
  have he : χ ((S.rep i).val * (a⁻¹*z)) = χ ((S.rep j).val * (a⁻¹*z)) :=
    congrArg Additive.ofMul (Units.ext h)
  rw [← sub_eq_zero,← map_sub,← sub_mul] at he
  change χ (a * (a⁻¹ * z)) = 0 at he
  rw [mul_inv_cancel_left₀ (norm_pos_iff.mp p)] at he
  exact hz he

include pos in
theorem UnitReps.nonzero (S : UnitReps D δ) (z : D)
    (hz : χ z ≠ 0) (bound : ‖z‖ ≤ δ * r)
    (b : S.I → k) (nz : ∃ i, b i ≠ 0) :
    ∃ y : D, ‖y‖ ≤ r ∧ ∑ i, (χ ((S.rep i).val * y)).toMul.val * b i ≠ 0 := by
  by_contra! no
  have li := (linearIndependent_monoidHom (Multiplicative (frequencyBall D r pos)) k).comp _
    (S.independent χ pos z hz bound)
  obtain ⟨i,hi⟩ := nz
  apply hi
  apply Fintype.linearIndependent_iff.mp li b _ i
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Function.comp_apply]
  simp_rw [mul_comm (b _)]
  exact no y.toAdd.val y.toAdd.property

theorem UnitReps.shift (S : UnitReps D δ) {w : D} (hw : ‖w‖ < 1) :
    ∃ p : Equiv.Perm S.I, ∀ i, ‖(S.rep i).val + w - (S.rep (p i)).val‖ < δ := by
  have hu (i) : ‖(S.rep i).val + w‖ = 1 := by
    have n : ‖w‖ < ‖(S.rep i).val‖ := by rw [S.norm]; exact hw
    rw [norm_add_eq_max_of_norm_ne_norm n.ne',max_eq_left n.le,S.norm]
  let a (i) := Units.mk0 _ (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero))
  choose f hf using fun i => S.cover (a i) (hu i)
  have inj : Function.Injective f := by
    intro i j eq
    have h := hf i
    rw [eq] at h
    have n := (norm_add_le_max _ _).trans_lt (max_lt h
      (show ‖(S.rep (f j)).val - (a j).val‖ < δ by rw [norm_sub_rev]; exact hf j))
    rw [sub_add_sub_cancel] at n
    change ‖(S.rep i).val + w - ((S.rep j).val + w)‖ < δ at n
    rw [add_sub_add_right_eq_sub] at n
    exact S.sep i j n
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

end
end ACSP.OddDivision
