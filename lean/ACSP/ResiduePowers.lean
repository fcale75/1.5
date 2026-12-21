import ACSP.TraceSwan

/-! # Frobenius powers on the units of a local field -/
namespace ACSP.Hecke
open Filter Topology IsLocalRing
noncomputable section
variable {L : Type} [NormedField L] [IsUltrametricDist L]
local notation "O" => integers L
local notation "π" => residue (integers L)
local notation "k" => ResidueField (integers L)

theorem small_of_zero_residue {x : O} (h : π x = 0) : ‖x.val‖ < 1 := by
  by_contra! ge
  let y : O := ⟨x.val⁻¹,by change ‖x.val⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ ge⟩
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le ge)
  have e : x*y = 1 := Subtype.ext (mul_inv_cancel₀ nz)
  have a := congrArg (π) e
  rw [map_mul,h,zero_mul,map_one] at a
  exact zero_ne_one a

variable {p : ℕ} [Fact p.Prime] (small : ‖(p:L)‖ < 1)

include small in
theorem return_power [ProperSpace L] {x : L} (hx : ‖x‖ ≤ 1) :
    ∃ q : ℕ, p ∣ q ∧ ‖x^q - x‖ < 1 := by
  let a : O := ⟨x,hx⟩
  have : CharP k p := residue_char small
  have bound (n : ℕ) : x^(p^n) ∈ Metric.closedBall (0:L) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  obtain ⟨y,_,φ,mono,lim⟩ := (isCompact_closedBall (0:L) 1).tendsto_subseq bound
  have t := (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).norm
  rw [sub_self,norm_zero] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds zero_lt_one)).exists
  let b := φ (n+1) - φ n
  have lt := mono (Nat.lt_succ_self n)
  have hb : 0 < b := Nat.sub_pos_of_lt lt
  have eq : π (a^(p^(φ n)) - a^(p^(φ (n+1)))) = 0 := small_residue hn
  rw [map_sub,_root_.map_pow,_root_.map_pow,show φ (n+1) = b+φ n from
    (Nat.sub_add_cancel lt.le).symm,pow_add,pow_mul,← sub_pow_char_pow] at eq
  refine ⟨p^b,dvd_pow_self _ hb.ne',small_of_zero_residue (x := a^(p^b)-a) ?_⟩
  rw [map_sub,_root_.map_pow,sub_eq_zero]
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero eq)).symm

include small in
theorem power_contraction {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (close : ‖x-y‖ < 1) {q : ℕ} (div : p ∣ q) {r : ℝ} (pos : 0 < r) (le : ‖x-y‖ ≤ r) :
    ‖x^q-y^q‖ < r := by
  let a : O := ⟨x,hx⟩
  let b : O := ⟨y,hy⟩
  have : CharP k p := residue_char small
  have e : π a = π b := sub_eq_zero.mp (by rw [← map_sub]; exact small_residue close)
  let z : O := ∑ i ∈ Finset.range q, a^i * b^(q-1-i)
  have zero : π z = 0 := by
    simp only [z,map_sum,map_mul,_root_.map_pow,e,geom_sum₂_self,
      (CharP.cast_eq_zero_iff k p q).mpr div,zero_mul]
  have eq : z.val * (x-y) = x^q-y^q := congrArg Subtype.val (geom_sum₂_mul a b q)
  rw [← eq,norm_mul]
  exact (mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left pos (small_of_zero_residue zero))

end
end ACSP.Hecke
