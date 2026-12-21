import ACSP.InertiaValues

/-! # Wild inertia and prime-to-residue-characteristic periods -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra


/-- The kernel of the action on the graded pieces of the valuation. -/
def wild (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] :
    Subgroup Gal(AlgebraicClosure K/K) where
  carrier := {g | ∀ x : AlgebraicClosure K, x ≠ 0 → ‖g x - x‖ < ‖x‖}
  one_mem' := by
    intro x hx
    change ‖x-x‖ < ‖x‖
    rw [sub_self,norm_zero]
    exact norm_pos_iff.mpr hx
  mul_mem' := by
    intro g h hg hh x hx
    change ‖g (h x) - x‖ < ‖x‖
    rw [← sub_add_sub_cancel (g (h x)) (g x) x]
    apply (norm_add_le_max _ _).trans_lt
    rw [← map_sub,norm_act]
    exact max_lt (hh x hx) (hg x hx)
  inv_mem' := by
    intro g hg x hx
    change ‖g.symm x - x‖ < ‖x‖
    rw [← norm_act g (g.symm x - x),map_sub,AlgEquiv.apply_symm_apply,norm_sub_rev]
    exact hg x hx

theorem wild_closed : IsClosed (wild K : Set G) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ¬ ∀ x : Ω, x ≠ 0 → ‖g x - x‖ < ‖x‖ at hg
  push Not at hg
  obtain ⟨x,hx,ge⟩ := hg
  filter_upwards [near_action g x] with h he
  intro mem
  exact ge.not_gt (he ▸ (show ‖h x - x‖ < ‖x‖ from mem x hx))

theorem wild_period {g : G} (hg : g ∈ wild K) {x : Ω} {n : ℕ}
    (hn : ‖(n:K)‖ = 1) (fix : (g^n) x = x) : g x = x := by
  by_contra ne
  let y := g x - x
  have nz : y ≠ 0 := sub_ne_zero.mpr ne
  have zero : ∑ i ∈ Finset.range n, (g^i) y = 0 := by
    calc
      _ = ∑ i ∈ Finset.range n, ((g^(i+1)) x - (g^i) x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold y
        rw [map_sub,pow_succ]
        rfl
      _ = (g^n) x - (g^0) x := Finset.sum_range_sub (fun i => (g^i) x) n
      _ = 0 := by rw [fix,pow_zero]; exact sub_self _
  obtain ⟨i,_,hi⟩ := exists_norm_finsetSum_le (Finset.range n) (fun i => (g^i) y - y)
  have small := hi.trans_lt ((wild K).pow_mem hg i y nz)
  have unit : ‖(n:Ω)‖ = 1 := by rw [← map_natCast (algebraMap K Ω),norm_base,hn]
  rw [Finset.sum_sub_distrib,zero,zero_sub,norm_neg,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,norm_mul,unit,one_mul] at small
  exact lt_irrefl _ small

end
end ACSP.LocalInertia
