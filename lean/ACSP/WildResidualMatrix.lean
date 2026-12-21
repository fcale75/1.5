import ACSP.WildTraces
import ACSP.PadicReduction
import ACSP.PrincipalSchur
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Detecting an odd-order matrix by its residual characteristic polynomial -/
namespace ACSP.Hecke.Wild
open Matrix IsUltrametricDist
noncomputable section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {m : ℕ} {z : K}

theorem torsion_near_one (unit : ‖(m : K)‖ = 1) (pow : z^m = 1) (near : ‖z-1‖ < 1) :
    z = 1 := by
  by_contra ne
  have small (i : ℕ) : ‖z^i-1‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,show z^i*z-1 = (z^i-1)*z + (z-1) by ring]
      apply (norm_add_le_max _ _).trans_lt
      rw [norm_mul]
      have hz : ‖z‖ ≤ 1 := by
        have t := (norm_add_le_max (z-1) 1).trans (max_le near.le (norm_one (α := K)).le)
        rwa [sub_add_cancel] at t
      exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ih) near
  have sum : ∑ i ∈ Finset.range m, z^i = 0 := by
    apply (mul_eq_zero_iff_left (sub_ne_zero.mpr ne)).mp
    rw [mul_comm,geom_sum_mul,pow,sub_self]
  obtain ⟨i,_,hi⟩ := exists_norm_finsetSum_le (Finset.range m) (fun i => z^i-1)
  have h := hi.trans_lt (small i)
  rw [Finset.sum_sub_distrib,sum,zero_sub,norm_neg,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,unit] at h
  exact lt_irrefl _ h

theorem residual_identity [CharZero K] [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) K) (pos : 0 < m) (unit : ‖(m:K)‖ = 1)
    (power : A^m = 1) (tr : ‖A.trace-2‖ < 1) (det : ‖A.det-1‖ < 1) : A = 1 := by
  have d : A.det = 1 := torsion_near_one unit (by rw [← det_pow,power,det_one]) det
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (toLin' A)
  have zp : z^m = 1 := by
    have he := hz.pow m
    rw [← toLin'_pow,power,toLin'_one] at he
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    exact smul_left_injective K hv.2 (hv.apply_eq_smul.symm.trans (one_smul K v).symm)
  have le : ‖z‖ ≤ 1 := by
    by_contra! lt
    have bad := one_lt_pow₀ lt pos.ne'
    rw [← norm_pow,zp,norm_one] at bad
    exact lt_irrefl _ bad
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hz
  rw [charpoly_toLin',charpoly_fin_two,d,Polynomial.IsRoot.def] at root
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C] at root
  have near : ‖z-1‖ < 1 := by
    have eq : (z-1)^2 = (A.trace-2)*z := by linear_combination root
    have lt : ‖(z-1)^2‖ < 1 := by
      rw [eq,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) le).trans_lt tr
    rw [norm_pow] at lt
    nlinarith
  rw [torsion_near_one unit zp near] at root
  exact finite_unipotent A (by linear_combination -root) d pos power

theorem odd_residual_identity (A : GL (Fin 2) (PadicAlgCl 2))
    (odd : Odd m) (power : A^m = 1)
    (tr : ‖A.val.trace-2‖ < 1) (det : ‖A.val.det-1‖ < 1) : A = 1 := by
  apply Units.ext
  refine residual_identity _ odd.pos ?_ ?_ tr det
  · rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)),PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr odd)
  · rw [← Units.val_pow_eq_pow_val,power,Units.val_one]

end
end ACSP.Hecke.Wild
