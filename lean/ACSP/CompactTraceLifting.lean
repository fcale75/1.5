import ACSP.FiniteTracePrecision
import ACSP.PseudoTraceRealization

/-! # Lifting simultaneous finite trace tests inside a finite-dimensional subspace

The algebraic closure of the 2-adic numbers need not be complete.
Compactness is used only on a finite-dimensional space over the base field. -/
namespace ACSP.LocalGroups.TracePrecision
open Topology Filter Hecke OddDivision
noncomputable section
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)

theorem close_iff (n : ℕ) (x y : O) : reduce n x = reduce n y ↔
    dist x.val y.val ≤ ‖(2:K)‖^n := by
  rw [Ideal.Quotient.eq,GaloisFamily.modulus,Ideal.mem_span_singleton,
    divisible (pow_ne_zero n (two_ne_zero : (2:O) ≠ 0)),dist_eq_norm]
  rw [show ((2:O)^n).val = (2:K)^n from map_pow (order K).subtype _ _ |>.trans
    (congrArg (· ^ n) (map_ofNat (order K).subtype 2)),norm_pow]
  rfl

theorem solve (E : Submodule ℚ_[2] K) [FiniteDimensional ℚ_[2] E]
    (T : ∀ n : ℕ, Residue n)
    (hit : ∀ u : Finset ℕ, ∃ x : O, x.val ∈ E ∧ ∀ n ∈ u, reduce n x = T n) :
    ∃ x : O, x.val ∈ E ∧ ∀ n, reduce n x = T n := by
  let _ := FiniteDimensional.proper ℚ_[2] E
  have reps (n : ℕ) : ∃ y : O, reduce n y = T n := by
    obtain ⟨y,_,h⟩ := hit {n}
    exact ⟨y,h n (by simp)⟩
  choose y hy using reps
  let A (n : ℕ) := (fun x : E => x.val) ⁻¹' Metric.closedBall (y n).val (‖(2:K)‖^n)
  have closed (n : ℕ) : IsClosed (A n) := Metric.isClosed_closedBall.preimage continuous_subtype_val
  have meet (u : Finset ℕ) : (Metric.closedBall (0:E) 1 ∩ ⋂ i ∈ u, A i).Nonempty := by
    obtain ⟨x,hx,h⟩ := hit u
    refine ⟨⟨_,hx⟩,?_,Set.mem_iInter₂.mpr fun n hn => ?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact x.property
    exact (close_iff _ _ _).mp ((h n hn).trans (hy n).symm)
  obtain ⟨x,hx,all⟩ := (isCompact_closedBall (0:E) 1).inter_iInter_nonempty A closed meet
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  refine ⟨⟨x.val,hx⟩,x.property,fun n => ?_⟩
  rw [← hy n,close_iff]
  exact Set.mem_iInter.mp all n

theorem continuous_of_reductions {G : Type} [TopologicalSpace G] (t : G → O)
    (smooth : ∀ n, IsLocallyConstant (fun g => reduce n (t g))) :
    Continuous (fun g => (t g).val) := by
  have decay : ‖(2:K)‖ < 1 := by simpa only [Nat.cast_ofNat] using padic_small 2
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos decay
  filter_upwards [(smooth n).eventually_eq g] with x hx
  exact lt_of_le_of_lt ((close_iff n _ _).mp hx) hn

theorem pseudo_of_reductions {G : Type} [Group G] (t : G → O)
    (h : ∀ n, TwoLines.PseudoTrace (fun g => reduce n (t g))) :
    TwoLines.PseudoTrace (fun g => (t g).val) := by
  have e : TwoLines.PseudoTrace t := by
    constructor
    · exact separate fun n => by rw [map_ofNat]; exact (h n).two
    · exact fun x y => separate (fun n => (h n).cyclic x y)
    · intro x y z
      apply separate
      intro n
      simp only [map_add,map_mul,map_sub]
      exact (h n).triple x y z
  constructor
  · rw [e.two]
    exact map_ofNat (order K).subtype 2
  · intro x y
    rw [e.cyclic]
  · intro x y z
    exact congrArg Subtype.val (e.triple x y z)

end
end ACSP.LocalGroups.TracePrecision
