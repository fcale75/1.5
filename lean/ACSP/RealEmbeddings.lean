import ACSP.MatrixMotion
import ACSP.OneVanishing

/-!
# Two extensions of the same real embedding

Every real embedding extends to an embedding of the quadratic
field in the complex numbers. The absolute values of an element
at the two extensions agree by its relative norm.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit NumberField Hermitian.QuaternionModel Transport
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def extendsReal (φ : E →+* ℂ) (σ : F →+* ℝ) : Prop :=
  ∀ x : F, φ (algebraMap F E x) = (σ x : ℂ)

omit [NumberField F] [IsTotallyReal F] in
theorem extension (σ : F →+* ℝ) : ∃ φ : E →+* ℂ, extendsReal φ σ := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp σ).toAlgebra
  let φ : E →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom,fun x => φ.commutes x⟩

omit [NumberField F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem restriction (φ : E →+* ℂ) : ∃ σ : F →+* ℝ, extendsReal φ σ := by
  have r := IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F E))
  exact ⟨r.embedding,fun x => (r.coe_embedding_apply x).symm⟩

theorem same_norm (ha : ∀ σ : F →+* ℝ, σ a < 0) {f g : E →+* ℂ}
    {σ : F →+* ℝ} (u : extendsReal f σ) (v : extendsReal g σ) (x : E) :
    ‖g x‖ = ‖f x‖ := by
  have e := (v (QuadraticAlgebra.norm x)).trans (u _).symm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul,map_mul,conjugate_quadratic ha,
    conjugate_quadratic ha,Complex.mul_conj,Complex.mul_conj,Complex.ofReal_inj,
    ← Complex.sq_norm,← Complex.sq_norm] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

def diagonalForm (a : F) (d : Fin 3 → Fˣ) :=
  (algebraMap F (QuadraticAlgebra F a 0)).mapMatrix (gramMatrix d).val

omit [NumberField F] [IsTotallyReal F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem form_at {f : E →+* ℂ} {σ : F →+* ℝ} (u : extendsReal f σ)
    (d : Fin 3 → Fˣ) :
    f.mapMatrix (diagonalForm a d) = diagonal (fun i => (σ (d i).val : ℂ)) := by
  ext i j
  by_cases e : i = j
  · subst j
    simpa [diagonalForm,gramMatrix] using u (d i).val
  simp [diagonalForm,gramMatrix,e]

end
end ACSP.Picard.NegativeLines
