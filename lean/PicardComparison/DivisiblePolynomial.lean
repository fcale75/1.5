import ACSP.AmpleEulerHomogeneity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # Integer-valued polynomials on a divisible direction

On the line through a class a in direction b the Euler characteristic is
a polynomial p. If b is divisible by n, p(1/n) is an integer by polynomial
interpolation. These integers converge to p(0), hence eventually equal it.
-/
namespace ACSP.Polarization.Snapper
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem constant_of_divisible {A : Type} [AddCommGroup A] (χ : A → ℤ) (a b : A)
    (poly : ∀ c : A, ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (χ (n • c + a) : ℝ))
    (div : ∀ n : ℕ, n ≠ 0 → ∃ c, n • c = b) : χ (b + a) = χ a := by
  obtain ⟨p,hp⟩ := poly b
  have zero : p.eval 0 = (χ a : ℝ) := by simpa using hp 0
  have integer (n : ℕ) (hn : n ≠ 0) : ∃ z : ℤ, p.eval (1 / (n:ℝ)) = (z:ℝ) := by
    obtain ⟨c,hc⟩ := div n hn
    obtain ⟨q,hq⟩ := poly c
    have e : p = q.comp (X * C (n:ℝ)) := by
      apply agree_large 0
      intro i _
      rw [eval_comp,eval_mul,eval_X,eval_C,← Nat.cast_mul,hq,hp,mul_smul,hc]
    refine ⟨χ (c+a),?_⟩
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [e,eval_comp,eval_mul,eval_X,eval_C,div_mul_cancel₀ _ nz]
    simpa using hq 1
  have lim : Tendsto (fun n : ℕ => p.eval (1 / (n:ℝ))) atTop (𝓝 (χ a : ℝ)) := by
    rw [← zero]
    exact (p.continuous.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp lim 1 one_pos).and
    (eventually_gt_atTop 0))
  have e : p = C (χ a : ℝ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ => 1 / ((m+n:ℕ):ℝ)) := by
      intro i j hij
      simp only [one_div,inv_inj] at hij
      exact Nat.add_left_cancel (Nat.cast_injective hij)
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨h,hi⟩ := hm (m+i) (Nat.le_add_right _ _)
    obtain ⟨z,hz⟩ := integer _ hi.ne'
    simp only [Set.mem_ofPred_eq]
    rw [hz,eval_C]
    rw [hz,Real.dist_eq] at h
    have t : |z - χ a| < (1:ℤ) := by exact_mod_cast h
    have eq : z = χ a := by rw [abs_lt] at t; omega
    rw [eq]
  have w := hp 1
  rw [e,eval_C,one_smul] at w
  exact_mod_cast w.symm

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.constant_of_divisible
