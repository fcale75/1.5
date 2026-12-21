import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # An abstract choice of complex coefficients -/
namespace ACSP.ClassSet
open Cardinal

theorem padic_cardinal (p : ℕ) [Fact p.Prime] : #(ℚ_[p]) = 𝔠 := by
  apply le_antisymm _ (continuum_le_cardinal_of_nontriviallyNormedField _)
  calc
    #(ℚ_[p]) ≤ #(CauSeq ℚ (padicNorm p)) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by simp only [mk_arrow,mk_eq_aleph0,lift_aleph0,aleph0_power_aleph0]

theorem padic_complex (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have e : #(PadicAlgCl p) = 𝔠 := by
    apply le_antisymm
    · apply (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      exact max_le (padic_cardinal p).le aleph0_lt_continuum.le
    exact (padic_cardinal p).ge.trans (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (e.symm ▸ aleph0_lt_continuum)
    (Cardinal.eq.mp (e.trans mk_complex.symm))

end ACSP.ClassSet

