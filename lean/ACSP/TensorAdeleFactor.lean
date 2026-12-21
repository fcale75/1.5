import ACSP.RationalAdeleFactor

/-! # Projection and extension by zero for the quadratic coefficient algebra -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Geometric Local Topology
open scoped Matrix NumberField.AdeleRing TensorProduct Classical
noncomputable section
local notation "S" => 𝔸ᶠ[ℚ]
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
variable (t : ℕ) [Fact t.Prime]
local notation "k" => ℚ_[t]

variable {F : Type} [Field F] [NumberField F] (a : F)
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "π" => onTensor (auxProjection t) a
set_option maxHeartbeats 1500000

def tensorInclude : (D) →ₗ[ℚ] (T) :=
  TensorProduct.map (auxInclude t) (LinearMap.id : E →ₗ[ℚ] E)

omit [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem tensorInclude_tmul (x : k) (y : E) :
    tensorInclude t a (x ⊗ₜ[ℚ] y) = auxInclude t x ⊗ₜ[ℚ] y := rfl

theorem projection_tensorInclude (z : D) :
    π (tensorInclude t a z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y => rw [tensorInclude_tmul,onTensor_tmul,auxProjection_include]

theorem tensorInclude_projection (z : T) :
    tensorInclude t a (π z) = ((1 - outside ℚ t) ⊗ₜ[ℚ] (1:E)) * z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,mul_add]
  | tmul x y =>
    rw [onTensor_tmul,tensorInclude_tmul,auxInclude_projection,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul]

variable (c : AdelicBase F) (v : HeightOneSpectrum (𝓞 F))

theorem local_tensorInclude_other (h : (t : 𝓞 F) ∉ v.asIdeal) (z : D) :
    localTensorEntry a c v (tensorInclude t a z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul x y =>
    have h' : (t : 𝓞 ℚ) ∉ (v.under (𝓞 ℚ)).asIdeal := by
      change algebraMap (𝓞 ℚ) (𝓞 F) (t : 𝓞 ℚ) ∉ v.asIdeal
      rwa [map_natCast]
    rw [tensorInclude_tmul,show auxInclude t x ⊗ₜ[ℚ] y =
        (auxInclude t x ⊗ₜ[ℚ] (1:E)) * ((1:S) ⊗ₜ[ℚ] y) by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul],
      map_mul,local_left,auxInclude_other t _ _ h',map_zero,map_zero,zero_mul]

theorem local_tensorInclude_prime (h : (t : 𝓞 F) ∈ v.asIdeal) (z : T) :
    localTensorEntry a c v (tensorInclude t a (π z)) = localTensorEntry a c v z := by
  have h' : (t : 𝓞 ℚ) ∈ (v.under (𝓞 ℚ)).asIdeal := by
    change algebraMap (𝓞 ℚ) (𝓞 F) (t : 𝓞 ℚ) ∈ v.asIdeal
    rwa [map_natCast]
  rw [tensorInclude_projection,map_mul,local_left]
  change algebraMap _ (Coeff v a) (liftScalar v (1 - outside ℚ t (v.under (𝓞 ℚ)))) * _ = _
  rw [at_prime _ h',sub_zero,map_one,map_one,one_mul]

end
end ACSP.Picard.Sim.Away.Quadratic

