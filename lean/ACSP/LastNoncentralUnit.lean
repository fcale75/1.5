import ACSP.PrincipalImage

/-! # Commutation with conjugates without local compactness

If every nontrivial image fails to commute with a conjugate, iterate
the commutator. At each step the distance to one is at most the
square of the previous distance. An open kernel rules this out. -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

open Filter Topology
variable {G : Type} [Group G] (π : Dˣ →* G)

omit [IsUltrametricDist D] in
theorem conjugate_size (a b : Dˣ) :
    ‖(b⁻¹*a*b).val-1‖ = ‖a.val-1‖ := by
  have eq : (b⁻¹*a*b).val-1 = b.val⁻¹ * (a.val-1) * b.val := by
    rw [Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_sub,sub_mul,
        mul_one,inv_mul_cancel₀ b.ne_zero]
  rw [eq,norm_mul,norm_mul,norm_inv,mul_comm _ ‖b.val‖,← mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr b.ne_zero),one_mul]

theorem commutator_size {a b : Dˣ} (ha : a ∈ principalUnits D)
    (hb : b ∈ principalUnits D) :
    ‖(⁅a,b⁆ : Dˣ).val-1‖ ≤ ‖a.val-1‖ * ‖b.val-1‖ := by
  have e := congrArg norm (bracket_bound_aux a b)
  rw [norm_mul,norm_mul,small_unit ha,small_unit hb,mul_one,mul_one,sub_eq_add_neg
    ((a.val-1)*(b.val-1))] at e
  apply e.trans_le
  apply (norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul,norm_mul,mul_comm ‖b.val-1‖,max_self]

variable {N : Type} [CommGroup N] (ν : Dˣ →* N)

theorem commuting_conjugates (op : IsOpen (π.ker : Set Dˣ))
    {d : Dˣ} (one : ν d = 1) (hd : d ∈ principalUnits D) (bad : π d ≠ 1) :
    ∃ a : Dˣ, ν a = 1 ∧ a ∈ principalUnits D ∧ π a ≠ 1 ∧
      ∀ b : Dˣ, Commute (π a) ((π b)⁻¹ * π a * π b) := by
  by_contra! no
  let r := ‖d.val-1‖
  have lt : r < 1 := hd
  have nn : 0 ≤ r := norm_nonneg _
  have step (n : ℕ) :
      ∃ a : Dˣ, ν a = 1 ∧ ‖a.val-1‖ ≤ r^(n+1) ∧ π a ≠ 1 := by
    induction n with
    | zero => exact ⟨d,one,by simp [r],bad⟩
    | succ n ih =>
      obtain ⟨a,na,le,ne⟩ := ih
      have sm : ‖a.val-1‖ ≤ r := le.trans (pow_le_of_le_one nn lt.le (Nat.succ_ne_zero n))
      have ha : a ∈ principalUnits D := sm.trans_lt lt
      obtain ⟨b,hb⟩ := no a na ha ne
      refine ⟨⁅a,b⁻¹*a*b⁆,?_,?_,?_⟩
      · rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
      · apply (commutator_size ha (principal_conjugate b ha)).trans
        rw [conjugate_size,pow_succ r (n+1)]
        exact mul_le_mul le sm (norm_nonneg _) (pow_nonneg nn _)
      rw [map_commutatorElement,map_mul,map_mul,map_inv,Ne,commutatorElement_eq_one_iff_commute]
      exact hb
  have near := op.mem_nhds (show (1:Dˣ) ∈ π.ker from π.ker.one_mem)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at near
  obtain ⟨W,nW,sub⟩ := near
  obtain ⟨ε,pos,sm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nW
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one nn lt).eventually
    (gt_mem_nhds pos) |>.exists
  obtain ⟨a,_,le,ne⟩ := step n
  apply ne
  apply sub
  apply sm
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact le.trans ((pow_le_pow_of_le_one nn lt.le (Nat.le_succ n)).trans hn.le)

end
end ACSP.OddDivision
