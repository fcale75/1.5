import ACSP.ReductionLifts

/-! # Successive squaring in the kernel of reduction at a place over two -/
namespace ACSP.Arithmetic.SLReduction
open Filter Topology Matrix IsLocalRing
noncomputable section
variable {R : Type} [CommRing R] [IsLocalRing R]
local notation "G" => SpecialLinearGroup (Fin 2) R
local notation "k" => ResidueField R
local notation "π" => residue R
local notation "m" => maximalIdeal R

theorem deeper (two : (2:R) ∈ m) (g : G) (hg : SpecialLinearGroup.map π g = 1) (n : ℕ) :
    ∀ i j, ((g ^ (2^n : ℕ)).val - 1) i j ∈ m^(n+1) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero,pow_one,pow_one,← residue_eq_zero_iff,Matrix.sub_apply,map_sub,sub_eq_zero]
    have h := congrArg Subtype.val hg
    rw [SpecialLinearGroup.map_apply_coe,SpecialLinearGroup.coe_one] at h
    change (π).mapMatrix g.val i j = (π).mapMatrix (1 : Matrix (Fin 2) (Fin 2) R) i j
    rw [h,map_one]
  | succ n ih =>
    let x := (g ^ (2^n : ℕ)).val
    have e : x ^ 2 - 1 = (x-1)*(x-1) + (2:R) • (x-1) := by
      rw [sq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,
        show (2:R) = 1 + 1 by norm_num,add_smul,one_smul]
      abel
    intro i j
    rw [pow_succ 2,pow_mul,SpecialLinearGroup.coe_pow,e,Matrix.add_apply,
      Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,pow_succ' _ (n+1)]
    apply Ideal.add_mem
    · refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul ?_ (ih l j)
      have h := Ideal.pow_le_pow_right (show 1 ≤ n+1 by omega) (ih i l)
      rw [pow_one] at h
      exact h
    exact Ideal.mul_mem_mul two (ih i j)

theorem contract [TopologicalSpace R] [IsTopologicalRing R] (adic : IsAdic m)
    (two : (2:R) ∈ m) (g : G) (hg : SpecialLinearGroup.map π g = 1) :
    Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1) := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let z := (1 : Matrix (Fin 2) (Fin 2) R) i j
  have h : Tendsto (fun n : ℕ => ((g ^ (2^n : ℕ)).val - 1) i j) atTop (𝓝 0) := by
    intro V hV
    obtain ⟨N,sub⟩ := (isAdic_iff.mp adic).2 V hV
    apply mem_map.mpr
    filter_upwards [eventually_ge_atTop N] with n hn
    exact sub (Ideal.pow_le_pow_right (show N ≤ n+1 by omega) (deeper two g hg n i j))
  simpa only [Matrix.sub_apply,z,sub_add_cancel,zero_add,Function.comp_def,
    SpecialLinearGroup.coe_one] using! h.add_const z

end
end ACSP.Arithmetic.SLReduction

