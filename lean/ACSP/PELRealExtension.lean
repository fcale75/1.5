import ACSP.PELComplex

/-! # Scalar extension to the product of the complex spaces -/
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

open Inversion.Index Module
open scoped TensorProduct
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "V" => Fin 3 → QuadraticAlgebra F a 0
local notation "W" => J → Fin 3 → ℂ

def embed : (V) →ₗ[ℚ] (W) where
  toFun x j i := φ j (x i)
  map_add' x y := by funext j i; simp
  map_smul' c x := by funext j i; exact (φ j).toRatAlgHom.toLinearMap.map_smul c (x i)

include ext in
theorem separate_places (z : J → ℝ) (x : V) :
    (fun j i => (z j : ℂ) * φ j (x i)) ∈ LinearMap.range ((embed φ).liftBaseChange ℝ) := by
  classical
  obtain ⟨r,hr⟩ := mulVec_surjective_iff_isUnit.mpr (coordinates_unit b) z
  refine ⟨∑ l, r l ⊗ₜ[ℚ] (fun i => algebraMap F E (b l) * x i),?_⟩
  funext j i
  simp only [map_sum,LinearMap.liftBaseChange_tmul, Finset.sum_apply,Pi.smul_apply,
    Complex.real_smul,embed,LinearMap.coe_mk,AddHom.coe_mk,map_mul,← mul_assoc,
    ← Finset.sum_mul]
  have h : ∑ l, real b j (b l) * r l = z j := congrFun hr j
  rw [← h,Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm,Complex.ofReal_mul,ext j]

theorem two_coordinates (u x : ℂ) (h : 0 < u.im) :
    ∃ r s : ℝ, (r:ℂ) + (s:ℂ)*u = x := by
  refine ⟨x.re - x.im / u.im * u.re, x.im / u.im,?_⟩
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,div_mul_cancel₀ _ h.ne']

include ext pos in
theorem onto_real : Function.Surjective ((embed φ).liftBaseChange ℝ) := by
  intro x
  choose r s e using fun j i => two_coordinates (φ j δ) (x j i) (pos j)
  change x ∈ LinearMap.range ((embed φ).liftBaseChange ℝ)
  have part (z : J → Fin 3 → ℝ) (v : E) :
      (fun j i => (z j i : ℂ) * φ j v) ∈ LinearMap.range ((embed φ).liftBaseChange ℝ) := by
    have eq : (fun j i => (z j i : ℂ) * φ j v) =
        ∑ l : Fin 3, (fun j i => (z j l : ℂ) * φ j ((Pi.single l v : Fin 3 → E) i)) := by
      funext j i
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ ne
        simp [Ne.symm ne]
      simp
    rw [eq]
    exact Submodule.sum_mem _ (fun l _ => separate_places b φ ext (fun j => z j l) (Pi.single l v))
  have eq : x = (fun j i => (r j i : ℂ) * φ j 1) + (fun j i => (s j i : ℂ) * φ j δ) := by
    funext j i
    simp [e]
  rw [eq]
  exact Submodule.add_mem _ (part r 1) (part s δ)

include ext pos in
theorem real_bijective : Function.Bijective ((embed φ).liftBaseChange ℝ) := by
  have dim : finrank ℝ (ℝ ⊗[ℚ] (V)) = finrank ℝ (W) := by
    rw [finrank_baseChange]
    simp only [finrank_pi_fintype,Complex.finrank_real_complex,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,← finrank_mul_finrank ℚ F E,finrank_eq_two,finrank_eq_card_basis b]
    ring
  have onto := onto_real b φ ext pos
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩

end
end ACSP.Picard.Sim.PEL
