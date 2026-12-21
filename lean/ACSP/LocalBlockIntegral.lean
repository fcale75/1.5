import ACSP.IntegralAway
import ACSP.AdeleBlocks

/-!
# Integrality of quadratic entries from their two by two matrices

For x + y √a the matrix entries include x, y and ay.
The square of y √a is the product y(ay). Thus no integrality
assumption on a, or on the chosen square root, is needed.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 E))

omit [NumberField F] [NumberField E] in
theorem under_away {t : ℕ} (h : (t : 𝓞 E) ∉ v.asIdeal) :
    (t : 𝓞 F) ∉ (v.under (𝓞 F)).asIdeal := by
  change algebraMap (𝓞 F) (𝓞 E) (t : 𝓞 F) ∉ v.asIdeal
  rwa [map_natCast]

theorem under_integral {x : F} (h : (v.under (𝓞 F)).valuation F x ≤ 1) :
    v.valuation E (algebraMap F E x) ≤ 1 := by
  obtain ⟨n,d,eq⟩ := (v.under (𝓞 F)).exists_primeCompl_mul_eq_of_integer x h
  have ext (y : 𝓞 F) : algebraMap F E (algebraMap (𝓞 F) F y) =
      algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) y) := by
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  have u : v.valuation E (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) d.val)) = 1 :=
    (valuation_eq_one_iff_notMem v).mpr d.property
  have e := congrArg (fun z => v.valuation E (algebraMap F E z)) eq
  rw [map_mul,ext,ext,map_mul,u,mul_one] at e
  exact e.trans_le (v.valuation_le_one _)
end

open QuadraticAlgebra
variable {a : F} [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

theorem entry_integral (v : HeightOneSpectrum (𝓞 E)) (z : E)
    (x : (v.under (𝓞 F)).valuation F z.re ≤ 1)
    (y : (v.under (𝓞 F)).valuation F z.im ≤ 1)
    (ay : (v.under (𝓞 F)).valuation F (a * z.im) ≤ 1) :
    v.valuation E z ≤ 1 := by
  have e : z = algebraMap F E z.re + algebraMap F E z.im * omega := by
    rw [← Algebra.smul_def,← mk_eq_add_smul_omega]
  rw [e]
  apply Valuation.map_add_le _ (under_integral v x)
  apply (sq_le_one_iff₀ zero_le).mp
  rw [← map_pow,mul_pow,pow_two (omega : E),omega_mul_omega_eq_algebraMap,
    map_zero,zero_mul,add_zero,pow_two,mul_comm _ (algebraMap F E a),← mul_assoc,← map_mul,map_mul]
  exact mul_le_one' (under_integral v ay) (under_integral v y)

end
end ACSP.Picard.Sim.Away
