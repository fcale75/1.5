import ACSP.ClosedResidue
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Reducing the algebraic closure of the p-adic numbers

The powers of an integral element lie in the compact unit ball of
a single finite extension. Hence two different powers have equal
reductions, giving a polynomial over the prime field.
-/
namespace ACSP.Hecke
open IsLocalRing Polynomial Topology Filter OddDivision
noncomputable section
open IntermediateField
variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers (PadicAlgCl p)

theorem padic_small (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem repeated_powers (a : O) :
    ∃ n m : ℕ, n < m ∧ (residue (O) a)^n = (residue (O) a)^m := by
  let E := ℚ_[p]⟮a.val⟯
  have alg := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a.val
  let _ : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional alg.isIntegral
  let _ := FiniteDimensional.proper ℚ_[p] E
  let x : E := ⟨a.val,mem_adjoin_simple_self _ _⟩
  have hx : ‖x‖ ≤ 1 := a.property
  have bound (n : ℕ) : x^n ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  obtain ⟨y,_,φ,mono,lim⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq bound
  have t := (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).norm
  rw [sub_self,norm_zero] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨φ n,φ (n+1),mono (Nat.lt_succ_self n),?_⟩
  rw [← _root_.map_pow,← _root_.map_pow,← sub_eq_zero,← map_sub]
  exact small_residue hn

set_option maxHeartbeats 500000 in
theorem padic_reduction (p : ℕ) [Fact p.Prime] :
    ∃ σ : order (PadicAlgCl p) →+* AlgebraicClosure (ZMod p), Function.Surjective σ := by
  let k := ResidueField (integers (PadicAlgCl p))
  let _ : CharP k p := residue_char (padic_small p)
  let _ : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  have alg : Algebra.IsAlgebraic (ZMod p) k := by
    constructor
    intro b
    obtain ⟨a,rfl⟩ := residue_surjective b
    obtain ⟨m,n,lt,eq⟩ := repeated_powers a
    refine ⟨X^m - X^n,sub_ne_zero.mpr (fun h => ?_),?_⟩
    · have d := congrArg Polynomial.natDegree h
      rw [natDegree_X_pow,natDegree_X_pow] at d
      exact lt.ne d
    rw [map_sub,_root_.map_pow,_root_.map_pow,aeval_X,eq,sub_self]
  let _ : IsAlgClosure (ZMod p) k := ⟨residue_closed _,alg⟩
  let e := IsAlgClosure.equiv (ZMod p) k (AlgebraicClosure (ZMod p))
  let π := residue (integers (PadicAlgCl p))
  exact ⟨e.toRingEquiv.toRingHom.comp π,e.surjective.comp (residue_surjective (R := integers (PadicAlgCl p)))⟩

end
end ACSP.Hecke
