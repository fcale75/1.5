import ACSP.DivisionOrder
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reduction of algebraically closed coefficients

Lift a monic polynomial to the valuation ring. Any root in the field
is integral, giving a root of the original polynomial after reduction.
-/
namespace ACSP.Hecke
open IsLocalRing Polynomial Topology Filter OddDivision
noncomputable section
theorem residue_closed {K : Type} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (ResidueField A) := by
  let _ : IsIntegrallyClosed A := (ValuationRing.integers A K).isIntegrallyClosed
  apply IsAlgClosed.of_exists_root
  intro f mon irr
  have lift : f ∈ Polynomial.lifts (residue A) :=
    (lifts_iff_coeff_lifts f).mpr fun n => residue_surjective _
  obtain ⟨g,eq,deg,hg⟩ := lifts_and_degree_eq_and_monic lift mon
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (g.map (algebraMap A K)) (by
    rw [hg.degree_map,deg]
    exact (degree_pos_of_irreducible irr).ne')
  rw [IsRoot.def,eval_map] at hx
  have int : IsIntegral A x := ⟨g,hg,hx⟩
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  rw [eval₂_at_apply] at hx
  have zero : g.eval a = 0 := (IsFractionRing.injective A K) (hx.trans (map_zero _).symm)
  exact ⟨residue A a,by rw [← eq,eval_map,eval₂_at_apply,zero,map_zero]⟩

variable (K : Type) [NormedField K] [IsUltrametricDist K]

def integers : ValuationSubring K where
  toSubring := order K
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀

variable {K}
theorem small_residue {x : integers K} (h : ‖x.val‖ < 1) : residue (integers K) x = 0 := by
  by_contra ne
  have u := (residue_ne_zero_iff_isUnit x).mp ne
  let y := (u.unit⁻¹).val
  have m : x.val * y.val = 1 := congrArg Subtype.val u.mul_val_inv
  have hy : ‖y.val‖ ≤ 1 := y.property
  have e := mul_le_mul_of_nonneg_left hy (norm_nonneg x.val)
  rw [← norm_mul,m,norm_one,mul_one] at e
  exact h.not_ge e

theorem residue_char {p : ℕ} [Fact p.Prime] (small : ‖(p:K)‖ < 1) :
    CharP (ResidueField (integers K)) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (residue (integers K))]
  apply small_residue
  exact_mod_cast small

end
end ACSP.Hecke
