import ACSP.LocalRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Local embeddings of number fields

Clear a denominator of a primitive element. Its integral minimal
polynomial agrees over the rationals with its separable minimal
polynomial. A local root therefore gives an embedding of the field.
-/
namespace ACSP.Auxiliary
open IntermediateField Polynomial

variable (E : Type*) [Field E] [NumberField E]

theorem integral_generator : ∃ y : E, IsIntegral ℤ y ∧ ℚ⟮y⟯ = ⊤ := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ E
  have alg := (IsFractionRing.isAlgebraic_iff ℤ ℚ E (x := x)).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨d,nd,int⟩ := alg.exists_integral_multiple
  refine ⟨d • x,int,top_unique ?_⟩
  rw [← hx,adjoin_simple_le_iff]
  have h := (ℚ⟮d • x⟯).smul_mem (mem_adjoin_simple_self ℚ (d • x)) (x := (d:ℚ)⁻¹)
  rw [← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (Int.cast_ne_zero.mpr nd)] at h
  simpa only [Int.cast_smul_eq_zsmul] using h

theorem large_embedding (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ Nonempty (E →ₐ[ℚ] ℚ_[t]) := by
  obtain ⟨y,hy,gen⟩ := integral_generator E
  have sep : (Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ y)).Separable := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy]
    exact Algebra.IsSeparable.isSeparable ℚ y
  obtain ⟨t,hp,gt,x,hx⟩ := large_local_root (minpoly.natDegree_pos hy) sep n
  let B := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral ℚ y) gen
  refine ⟨t,hp,gt,⟨B.lift x ?_⟩⟩
  rw [show B.gen = y from PowerBasis.ofAdjoinSimpleEqTop_gen _ _,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy]
  exact hx

end ACSP.Auxiliary
