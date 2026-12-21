import ACSP.RamificationTermination

/-! # The Swan sum for an irreducible two-dimensional representation

The subgroup denoted by lowerWild E π i has lower index i+1.
At a positive last lower break b, the upper break is the sum of
the orders of groups 1 through b, divided by the inertia order.
-/
namespace ACSP.LocalInertia
open Matrix Filter
attribute [local instance] closureNorm ultra
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable {E : IntermediateField K (AlgebraicClosure K)} {π : AlgebraicClosure K}
    {τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}

def IrreducibleColumns (τ : G →* GL (Fin 2) k) : Prop :=
  ∀ V : Submodule k (Fin 2 → k), (∀ g x, x ∈ V → (τ g).val *ᵥ x ∈ V) → V ≠ ⊥ → V = ⊤

theorem lower_conjugate [IsGalois K E] {i : ℕ} {g : G} (hg : g ∈ lowerWild E π i)
    (h : G) : h * g * h⁻¹ ∈ lowerWild E π i := by
  refine ⟨wild_normal.conj_mem g hg.1 h,?_⟩
  intro x hx small
  have mem : h.symm x ∈ E := by
    have eq := h.symm.restrictNormal_commutes E (⟨x,hx⟩ : E)
    rw [← show ((h.symm.restrictNormal E (⟨x,hx⟩ : E)) : Ω) = h.symm x from eq]
    exact Subtype.property _
  have le := hg.2 (h.symm x) mem (by rwa [norm_act])
  rw [← norm_act h (g (h.symm x) - h.symm x),map_sub,AlgEquiv.apply_symm_apply] at le
  exact le

theorem lower_decreasing (small : ‖π‖ < 1) {i j : ℕ} (h : i ≤ j) :
    lowerWild E π j ⊆ lowerWild E π i := by
  intro g hg
  refine ⟨hg.1,fun x hx le => (hg.2 x hx le).trans ?_⟩
  exact pow_le_pow_of_le_one (norm_nonneg _) small.le (by omega)

theorem lower_fixed_bot [IsGalois K E] (irr : IrreducibleColumns τ) {i : ℕ}
    (moves : ∃ g ∈ lowerWild E π i, τ g ≠ 1) :
    fixedColumns τ (lowerWild E π i) = ⊥ := by
  have stable (h : G) (x : Fin 2 → k) (hx : x ∈ fixedColumns τ (lowerWild E π i)) :
      (τ h).val *ᵥ x ∈ fixedColumns τ (lowerWild E π i) := by
    intro g hg
    have a := hx _ (lower_conjugate hg h⁻¹)
    rw [inv_inv] at a
    rw [mulVec_mulVec,← Units.val_mul,← map_mul,
      show g*h = h*(h⁻¹*g*h) by group,map_mul,Units.val_mul,← mulVec_mulVec,a]
  by_contra ne
  have full := irr _ stable ne
  obtain ⟨g,hg,e⟩ := moves
  apply e
  apply Units.ext
  rw [Units.val_one]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [one_mulVec]
  have fix : Pi.single j 1 ∈ fixedColumns τ (lowerWild E π i) := by rw [full]; trivial
  exact fix g hg

def lowerMass (E : IntermediateField K Ω) (π : Ω) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, restrictions E (lowerWild E π i)

/-- Positive upper break computed on a finite Galois extension through
which the action of wild inertia factors. The last active group is G_b. -/
def UpperBreak (τ : G →* GL (Fin 2) k) (d : ℚ) : Prop :=
  ∃ (E : IntermediateField K Ω) (π : Ω) (b : ℕ),
    FiniteDimensional K E ∧ IsGalois K E ∧
    π ∈ E ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖) ∧
    0 < b ∧
    (∃ g ∈ lowerWild E π (b-1), τ g ≠ 1) ∧
    (∀ g ∈ lowerWild E π b, τ g = 1) ∧
    d = (lowerMass E π b : ℚ) / restrictions E (inertia K)

theorem swanSum_of_break [IsGalois K E] (irr : IrreducibleColumns τ)
    (small : ‖π‖ < 1) {b m : ℕ} (le : b ≤ m)
    (moves : ∃ g ∈ lowerWild E π (b-1), τ g ≠ 1)
    (stop : ∀ g ∈ lowerWild E π b, τ g = 1) :
    swanSum E π τ m = lowerMass E π b * 2 := by
  unfold swanSum lowerMass
  rw [Finset.sum_mul]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono le) ?_).symm ?_
  · intro i _ hi
    have bi := not_lt.mp (mt Finset.mem_range.mpr hi)
    have full : fixedColumns τ (lowerWild E π i) = ⊤ := by
      apply top_unique
      intro x _ g hg
      rw [stop g (lower_decreasing small bi hg),Units.val_one,one_mulVec]
    rw [full,finrank_top,Module.finrank_pi,Fintype.card_fin,tsub_self,mul_zero]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨g,hg,ne⟩ := moves
  have ilt := Finset.mem_range.mp hi
  have zero : fixedColumns τ (lowerWild E π i) = ⊥ :=
    lower_fixed_bot irr ⟨g,lower_decreasing small (by omega) hg,ne⟩
  rw [zero,finrank_bot,tsub_zero]

theorem UpperBreak.conductor {n : ℕ} (depth : UpperBreak τ ((n:ℚ) / 2))
    (irr : IrreducibleColumns τ) :
    Swan τ n ∧ fixedColumns τ (inertia K) = ⊥ := by
  obtain ⟨E,π,b,fd,gal,mem,pos,small,mx,_,moves,stop,eq⟩ := depth
  obtain ⟨m,last,le⟩ := ((lower_terminates E small).and (eventually_ge_atTop b)).exists
  have ip := restrictions_pos E
  have kill (g : G) (hg : g ∈ wild K) (fix : ∀ x ∈ E, g x = x) : τ g = 1 := by
    apply stop
    refine ⟨hg,fun x hx _ => ?_⟩
    rw [fix _ hx,sub_self,norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  constructor
  · refine ⟨E,π,m,fd,gal,mem,pos,small,mx,kill,last,ip,?_⟩
    rw [swanSum_of_break irr small le moves stop,mul_comm]
    exact_mod_cast (div_eq_div_iff (by norm_num : (2:ℚ) ≠ 0)
      (by exact_mod_cast ip.ne' : (restrictions E (inertia K) : ℚ) ≠ 0)).mp eq
  apply bot_unique
  intro x hx
  have h : x ∈ fixedColumns τ (lowerWild E π (b-1)) := fun g hg => hx g (wild_inertia hg.1)
  rwa [lower_fixed_bot irr moves] at h

end
end ACSP.LocalInertia
