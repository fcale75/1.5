import ACSP.HurwitzPrincipalPowers

/-! # Successive p-powers in the first principal subgroup converge to one -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

theorem power_limit (X : Matrix I I ℤ_[p]) (h : PadicInt.toZMod.mapMatrix X = 1) :
    Tendsto (fun n : ℕ => X^(p^n)) atTop (𝓝 1) := by
  have small : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => norm_nonneg _) ?_
  intro n
  obtain ⟨Y,e⟩ := factor_power X h n
  change ‖(X^(p^n) - 1) i j‖ ≤ ‖(p : ℤ_[p])‖ ^ n
  rw [e,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

open Hermitian.ScalarPoints

abbrev CompactSp (p : ℕ) [Fact p.Prime] := GroupSp (Fin 3) ℤ_[p]

def reduce (p : ℕ) [Fact p.Prime] : CompactSp p →* Sp.GroupSp (Fin 3) (ZMod p) :=
  mapSp PadicInt.toZMod

def embed (p : ℕ) [Fact p.Prime] : CompactSp p →* Sp.GroupSp (Fin 3) ℚ_[p] :=
  mapSp PadicInt.Coe.ringHom

theorem principal_limit (g : CompactSp p) (h : reduce p g = 1) :
    Tendsto (fun n : ℕ => g^(p^n)) atTop (𝓝 1) := by
  have e : PadicInt.toZMod.mapMatrix g.val = 1 := congrArg Subtype.val h
  rw [tendsto_subtype_rng]
  have eq (n : ℕ) : (g^n).val = g.val^n :=
    _root_.map_pow (symplecticGroup (Fin 3) ℤ_[p]).subtype g n
  simp only [eq]
  exact power_limit g.val e

end
end ACSP.Hurwitz.Integral
