import ACSP.PELGroup
import ACSP.RealTraceMatrix

/-! # The CM type and trace for the quadratic field of the plane -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Hermitian.QuaternionModel NegativeLines QuadraticAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)

omit [NumberField F] [IsTotallyReal F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem root_nonzero : δ ≠ 0 := by
  intro e
  have h := congrArg QuadraticAlgebra.im e
  exact one_ne_zero (α := F) h

omit [NumberField F] [IsTotallyReal F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem root_star : star δ = -δ := by
  have h := algebraMap_trace_eq_add_star δ
  rw [trace_omega,map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

include ha in
theorem positive_extension (σ : F →+* ℝ) :
    ∃ φ : E →+* ℂ, extendsReal φ σ ∧ 0 < (φ δ).im := by
  obtain ⟨φ,h⟩ := extension (a := a) σ
  have e := conjugate_quadratic ha φ δ
  rw [root_star,map_neg] at e
  have z : (φ δ).re = 0 := by
    have r := congrArg Complex.re e
    rw [Complex.neg_re,Complex.conj_re] at r
    linarith
  rcases lt_trichotomy 0 (φ δ).im with pos | zero | neg
  · exact ⟨φ,h,pos⟩
  · exact False.elim ((map_ne_zero φ).mpr root_nonzero (Complex.ext z zero.symm))
  refine ⟨(starRingEnd ℂ).comp φ,fun x => ?_,?_⟩
  · rw [RingHom.comp_apply,h,Complex.conj_ofReal]
  rw [RingHom.comp_apply,Complex.conj_im]
  exact neg_pos.mpr neg

omit [IsTotallyReal F] in
theorem relative_trace (x : E) : Algebra.trace ℚ E x =
    Algebra.trace ℚ F (QuadraticAlgebra.trace x) := by
  have inv : Algebra.trace ℚ E (star x) = Algebra.trace ℚ E x :=
    Algebra.trace_eq_of_algEquiv starRingAut.toRatAlgEquiv x
  have e := congrArg (Algebra.trace ℚ E) (algebraMap_trace_eq_add_star x)
  rw [map_add,inv,← Algebra.trace_trace (S := F),Algebra.trace_algebraMap,finrank_eq_two,
    two_smul,map_add] at e
  linarith

open Inversion.Index
variable {J : Type} [Fintype J] (b : Module.Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j))

include ha ext in
theorem cm_trace (x : E) : (Algebra.trace ℚ E x : ℝ) = ∑ j, 2 * (φ j x).re := by
  rw [relative_trace,trace_sum b]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg Complex.re (ext j (QuadraticAlgebra.trace x))
  rw [algebraMap_trace_eq_add_star,map_add,conjugate_quadratic ha,
    Complex.add_re,Complex.conj_re,Complex.ofReal_re] at h
  rw [← h,two_mul]

include ha in
theorem diagonal_hermitian (σ : F →+* ℝ) : (diagonalForm a d)ᴴ = diagonalForm a d := by
  obtain ⟨f,h⟩ := extension (a := a) σ
  apply Matrix.ext
  intro i j
  apply f.injective
  rw [conjTranspose_apply,conjugate_quadratic ha]
  change conj (f.mapMatrix (diagonalForm a d) j i) = f.mapMatrix (diagonalForm a d) i j
  rw [form_at h]
  by_cases e : i = j
  · subst j
    simp
  simp [e,Ne.symm e]

end
end ACSP.Picard.Sim.PEL
