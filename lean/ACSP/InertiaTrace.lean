import ACSP.InertiaOrbit

/-! # A trace over cosets of an open subgroup -/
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


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem out_apply {z : Ω} (hz : ∀ h ∈ H, h z = z) (g : G) :
    (QuotientGroup.mk g : Q).out z = g z := by
  obtain ⟨h,eq⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [eq]
  change g (h.val z) = g z
  rw [hz h.val h.property]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem trace_rational [CharZero K] [Fintype (Gal(AlgebraicClosure K/K) ⧸ H)]
    {z : Ω} (hz : ∀ h ∈ H, h z = z) :
    ∃ a : K, algebraMap K Ω a = ∑ q : Q, q.out z := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm Q) (fun q => q.out z))
  apply Finset.sum_congr rfl
  intro q _
  induction q using QuotientGroup.induction_on with
  | _ k =>
    change g ((QuotientGroup.mk k : Q).out z) = (QuotientGroup.mk (g*k) : Q).out z
    rw [out_apply hz,out_apply hz]
    rfl

theorem trace_bound [CharZero K] [Fintype (Gal(AlgebraicClosure K/K) ⧸ H)]
    {y : Ω} (miss : ∀ a : K, ‖a‖ ≠ ‖y‖)
    {z : Ω} (hz : ∀ h ∈ H, h z = z) (bound : ‖z‖ ≤ ‖y‖) :
    ‖∑ q : Q, q.out z‖ < ‖y‖ := by
  obtain ⟨a,ha⟩ := trace_rational hz
  refine lt_of_le_of_ne (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_) ?_
  · intro q _
    rw [norm_act]
    exact bound
  · rw [← ha,norm_base]
    exact miss a

theorem out_separates [CharZero K] {S : Set Ω} (bound : ∀ a ∈ S, ‖a‖ ≤ 1)
    (eq : H = fixing S) {q : Q} (ne : q ≠ e) :
    ∃ b : Ω, ‖b‖ ≤ 1 ∧ (∀ h ∈ H, h b = b) ∧ 1 ≤ ‖q.out b - b‖ := by
  subst H
  apply separate S bound
  intro mem
  apply ne
  have h : (QuotientGroup.mk q.out : G ⧸ fixing S) = q := Quotient.out_eq q
  rw [← h]
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  rwa [inv_one,one_mul]

end
end ACSP.LocalInertia
