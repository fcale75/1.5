import ACSP.DiagonalTorus
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generation by contraction from a split root group description

For a cocharacter, a root group has weight zero, positive or negative.
The zero weight groups centralize the chosen element. For the remaining
groups, one of the two directions of iteration contracts the parameter.
-/
namespace ACSP.Detection
open Filter Topology
noncomputable section
variable {G K : Type} [Group G] [TopologicalSpace G] [NontriviallyNormedField K]

/-- The part of the split group structure used here. -/
structure RootGroups (τ : Kˣ → G) where
  I : Type
  x : I → K → G
  cont : ∀ i, Continuous (x i)
  zero : ∀ i, x i 0 = 1
  weight : I → ℤ
  scale : ∀ i a (u : Kˣ), τ u * x i a * (τ u)⁻¹ = x i ((u:K)^weight i * a)
  generate : Subgroup.closure (Set.range fun y : I × K => x y.1 y.2) = ⊤

theorem contracted_parameter {x : K → G} (ct : Continuous x) (zero : x 0 = 1)
    {t : G} {b : K} (conj : ∀ a, t * x a * t⁻¹ = x (b*a)) (lt : ‖b‖ < 1)
    (a : K) : x a ∈ contracted t := by
  have iter (n : ℕ) : t^n * x a * (t^n)⁻¹ = x (b^n * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' t,mul_inv_rev,mul_assoc t,← mul_assoc _ _ t⁻¹,mul_assoc t,
        ih,conj,pow_succ' b,mul_assoc]
  have h := ct.tendsto 0
  rw [zero] at h
  have h' := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const a
  rw [zero_mul] at h'
  intro U hU
  obtain ⟨n,hn⟩ := ((h.comp h').eventually hU).exists
  refine ⟨n,?_⟩
  rw [zpow_natCast,iter]
  exact hn

omit [NontriviallyNormedField K] in
theorem contracted_inverse {t g : G} (h : g ∈ contracted t⁻¹) : g ∈ contracted t := by
  intro U hU
  obtain ⟨n,e⟩ := h U hU
  exact ⟨-n,by simpa only [inv_zpow,zpow_neg] using e⟩

variable {τ : Kˣ → G} (R : RootGroups τ) {u : Kˣ}

theorem RootGroups.dichotomy (hu : ‖(u:K)‖ < 1) (i : R.I) (a : K) :
    Commute (R.x i a) (τ u) ∨ R.x i a ∈ contracted (τ u) := by
  have small (n : ℕ) (hn : 0 < n) : ‖(u:K)^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hn.ne'
  have eq := R.scale i
  cases h : R.weight i with
  | ofNat n =>
    cases n with
    | zero =>
      left
      have e := eq a u
      rw [h,Int.ofNat_eq_natCast,Int.ofNat_zero,zpow_zero,one_mul,mul_inv_eq_iff_eq_mul] at e
      exact e.symm
    | succ n =>
      right
      apply contracted_parameter (R.cont i) (R.zero i) _ (small (n+1) (by omega))
      intro b
      simpa only [h,Int.ofNat_eq_natCast,zpow_natCast] using eq b u
  | negSucc n =>
    right
    apply contracted_inverse
    apply contracted_parameter (R.cont i) (R.zero i) _ (small (n+1) (by omega))
    intro b
    have e := eq ((u:K)^(n+1)*b) u
    rw [h,zpow_negSucc,inv_mul_cancel_left₀ (pow_ne_zero _ u.ne_zero)] at e
    rw [inv_inv,← e]
    group

variable [ContinuousMul G]

include R in
theorem RootGroups.normal (hu : ‖(u:K)‖ < 1) : (movers (τ u)).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← R.generate]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨i,a⟩,rfl⟩
  rcases R.dichotomy hu i a with h | h
  · exact centralizer_normalizes h
  exact Subgroup.le_normalizer (Subgroup.subset_closure h)

include R in
theorem RootGroups.contraction [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (hu : ‖(u:K)‖ < 1) (nc : τ u ∉ Subgroup.center G) : movers (τ u) = ⊤ := by
  have noncentral : ¬ movers (τ u) ≤ Subgroup.center G := by
    intro le
    have all : (⊤ : Subgroup G) ≤ Subgroup.centralizer {τ u} := by
      rw [← R.generate]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i,a⟩,rfl⟩
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      rcases R.dichotomy hu i a with h | h
      · exact h
      exact (Subgroup.mem_center_iff.mp (le (Subgroup.subset_closure h)) (τ u)).symm
    exact nc (Subgroup.mem_center_iff.mpr fun g =>
      Subgroup.mem_centralizer_singleton_iff.mp (all (Subgroup.mem_top g)))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp noncentral
  have := R.normal hu
  have trivial := OddDivision.trivial_of_noncentral (QuotientGroup.mk' (movers (τ u))) x nx
    ((QuotientGroup.eq_one_iff _).mpr hx)
  exact top_unique fun g _ => (QuotientGroup.eq_one_iff g).mp (trivial g)

end
end ACSP.Detection
