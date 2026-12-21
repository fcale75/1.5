import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Discriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace form at real places

Index the embeddings by the same finite set as a rational basis.
The change of coordinates is invertible by the discriminant formula.
-/
namespace ACSP.Inversion.Index
open NumberField ComplexEmbedding Matrix Module
noncomputable section
variable {F I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I]

def places (b : Basis I ℚ F) : I ≃ (F →ₐ[ℚ] ℂ) :=
  Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ F ℂ).symm)

def real (b : Basis I ℚ F) (i : I) : F →+* ℝ :=
  (IsTotallyReal.complexEmbedding_isReal (places b i).toRingHom).embedding

omit [DecidableEq I] in
theorem real_coe (b : Basis I ℚ F) (i : I) (x : F) :
    (real b i x : ℂ) = places b i x :=
  (IsTotallyReal.complexEmbedding_isReal (places b i).toRingHom).coe_embedding_apply x

omit [DecidableEq I] in
theorem real_bijective (b : Basis I ℚ F) : Function.Bijective (real b) := by
  constructor
  · intro i j h
    apply (places b).injective
    ext x
    rw [← real_coe, ← real_coe, h]
  · intro σ
    let φ := (Complex.ofRealHom.comp σ).toRatAlgHom
    obtain ⟨i,hi⟩ := (places b).surjective φ
    refine ⟨i, ?_⟩
    ext x
    apply Complex.ofReal_injective
    rw [real_coe, hi]
    rfl

omit [DecidableEq I] in
theorem trace_sum (b : Basis I ℚ F) (a : F) :
    (Algebra.trace ℚ F a : ℝ) = ∑ i, real b i a := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_sum]
  change algebraMap ℚ ℂ (Algebra.trace ℚ F a) = _
  rw [trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (places b) _ _ (fun i => real_coe b i a)).symm

def coordinates (b : Basis I ℚ F) : Matrix I I ℝ := of fun i j => real b i (b j)

def form (b : Basis I ℚ F) (d : F) : Matrix I I ℝ :=
  of fun i j => (Algebra.trace ℚ F (d * b i * b j) : ℝ)

theorem coordinates_unit (b : Basis I ℚ F) : IsUnit (coordinates b) := by
  have eq : Complex.ofRealHom.mapMatrix (coordinates b)ᵀ =
      Algebra.embeddingsMatrixReindex ℚ ℂ b (places b) := by
    ext i j
    exact real_coe b j (b i)
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b (places b)
  rw [← eq, ← RingHom.map_det, det_transpose] at h
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro z
  rw [z, map_zero, zero_pow (by decide)] at h
  exact (Algebra.discr_not_zero_of_basis ℚ b)
    ((algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm))

theorem form_eq (b : Basis I ℚ F) (d : F) :
    form b d = (coordinates b)ᵀ * diagonal (fun i => real b i d) * coordinates b := by
  ext i j
  rw [form, of_apply, trace_sum b, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_diagonal, transpose_apply, coordinates, of_apply, of_apply, map_mul, map_mul,
    mul_comm (real b l d)]

end
end ACSP.Inversion.Index
