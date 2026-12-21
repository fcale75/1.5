import ACSP.InertiaTrace

/-! # Inertia fixes only elements whose absolute value occurs in the ground field -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {H : Subgroup Gal(AlgebraicClosure K/K)}
local notation "Q" => G ⧸ H
local notation "e" => (QuotientGroup.mk (1 : G) : Q)


/-- Given two distinct cosets, multiplying by b over the fixed field
and subtracting one conjugate of b cancels that coset. The coefficient
of the identity still has absolute value at least one. -/
theorem isolate [CharZero K] [Fintype (Gal(AlgebraicClosure K/K) ⧸ H)]
    {S : Set Ω} (bound : ∀ a ∈ S, ‖a‖ ≤ 1) (eq : H = fixing S)
    {y : Ω} (hy : ∀ h ∈ H, h y = y)
    (T : Finset Q) (outside : e ∉ T)
    (w : Q → Ω) (large : 1 ≤ ‖w e‖) (supp : ∀ i, i ≠ e → i ∉ T → w i = 0)
    (small : ∀ z : Ω, (∀ h ∈ H, h z = z) → ‖z‖ ≤ ‖y‖ →
      ‖∑ i : Q, w i * i.out z‖ < ‖y‖) : False := by
  classical
  induction T using Finset.induction_on generalizing w with
  | empty =>
    have bad := small y hy le_rfl
    rw [Finset.sum_eq_single e _ (by simp),out_apply hy,norm_mul,norm_act] at bad
    · exact bad.not_ge (le_mul_of_one_le_left (norm_nonneg _) large)
    · intro i _ ne
      rw [supp i ne (by simp),zero_mul]
  | @insert i T hi ih =>
    obtain ⟨hne,he⟩ := not_or.mp (mt Finset.mem_insert.mpr outside)
    obtain ⟨b,hb,fix,sep⟩ := out_separates bound eq (Ne.symm hne)
    let u := fun j : Q => w j * (j.out b - i.out b)
    refine ih he u ?_ ?_ ?_
    · unfold u
      rw [norm_mul,out_apply fix]
      change 1 ≤ ‖w e‖ * ‖b - i.out b‖
      rw [norm_sub_rev]
      exact one_le_mul_of_one_le_of_one_le large sep
    · intro j ne hj
      unfold u
      by_cases a : j = i
      · rw [a,sub_self,mul_zero]
      · rw [supp j ne (mt Finset.mem_insert.mp (not_or.mpr ⟨a,hj⟩)),zero_mul]
    · intro z hz le
      have first := small (b*z) (by intro h hh; rw [map_mul,fix h hh,hz h hh])
        (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans le)
      have second : ‖i.out b * ∑ j : Q, w j * j.out z‖ < ‖y‖ := by
        rw [norm_mul,norm_act]
        exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (small z hz le)
      apply lt_of_eq_of_lt _ (sub_bound.trans_lt (max_lt first second))
      congr 1
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      unfold u
      rw [map_mul]
      ring

theorem value [CharZero K] (y : Ω) (hy : ∀ g ∈ inertia K, g y = y) :
    ∃ a : K, ‖a‖ = ‖y‖ := by
  classical
  obtain ⟨S,bound,op,fix⟩ := finite_choice y hy
  have := Subgroup.quotient_finite_of_isOpen _ op
  let := Fintype.ofFinite (G ⧸ fixing (S : Set Ω))
  by_contra! miss
  exact isolate (S := (S : Set Ω)) bound rfl fix
    (Finset.univ.erase (QuotientGroup.mk 1)) (Finset.notMem_erase _ _) (fun _ => 1)
    norm_one.ge (fun i ne hn => (hn (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)).elim)
    (fun z hz le => by simpa only [one_mul] using trace_bound miss hz le)

end
end ACSP.LocalInertia
