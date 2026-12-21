import ACSP.AdelicQuadraticTensor
import ACSP.QuadraticRestrictedMatrices

/-! # The adelic PEL equation is the family of local similitude equations

Only the base field comparison is an input. In particular, the coefficient
algebra at a place of F can be split or nonsplit. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] (a : F)
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Local NegativeLines
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
local notation "U" => GL (Fin 3) (T)

structure AdelicBase (F : Type) [Field F] [NumberField F] where
  equiv : 𝔸ᶠ[ℚ] ⊗[ℚ] F ≃+* 𝔸ᶠ[F]
  right : ∀ x : F, equiv ((1:𝔸ᶠ[ℚ]) ⊗ₜ[ℚ] x) = algebraMap F 𝔸ᶠ[F] x
  left : ∀ (s : 𝔸ᶠ[ℚ]) (v : HeightOneSpectrum (𝓞 F)),
    equiv (s ⊗ₜ[ℚ] (1:F)) v = liftScalar v (s (v.under (𝓞 ℚ)))

variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)

def adelicCoefficients : (T) ≃+* (D) :=
  RingEquiv.ofBijective _ (compare_bijective a c.equiv c.right)

def adelicPairs : ((S)ˣ × (U)) ≃* Raw a :=
  (MulEquiv.refl _).prodCongr (Units.mapEquiv
    (adelicCoefficients a c).mapMatrix.toMulEquiv)

set_option maxHeartbeats 900000 in
def localTensorEntry : (T) →+* (Coeff v a) :=
  (extend (algebraMap F (A) a) (evalAt v)).comp (adelicCoefficients a c).toRingHom

theorem local_right (z : E) :
    localTensorEntry a c v ((1:S) ⊗ₜ[ℚ] z) = extend a (i) z := by
  change extend (algebraMap F (A) a) (evalAt v) (compareTensor a c.equiv _) = _
  rw [compare_right]
  rfl

theorem local_left (s : S) :
    localTensorEntry a c v (s ⊗ₜ[ℚ] (1:E)) =
    algebraMap (v.adicCompletion F) (Coeff v a) (liftScalar v (s (v.under (𝓞 ℚ)))) := by
  change extend (algebraMap F (A) a) (evalAt v) (compareTensor a c.equiv _) = _
  rw [compare_tmul,map_one,mul_one,← c.left]
  rfl

theorem local_star (z : T) :
    localTensorEntry a c v (starOver a (S) z) = star (localTensorEntry a c v z) := by
  change extend (algebraMap F (A) a) (evalAt v) (compareTensor a c.equiv (starOver a (S) z)) =
    star (extend (algebraMap F (A) a) (evalAt v) (compareTensor a c.equiv z))
  rw [compare_star]
  ext <;> simp [extend]

theorem local_matrix_eq (X Y : Mat (T)) :
    X = Y ↔ ∀ w : Pl, (localTensorEntry a c w).mapMatrix X =
      (localTensorEntry a c w).mapMatrix Y :=
  ⟨by rintro rfl w; rfl,fun h =>
    (adelicCoefficients a c).mapMatrix.injective (atPlace_ext (a := a) h)⟩

set_option maxHeartbeats 1200000 in
theorem adelic_equation (x : (S)ˣ × (U)) :
    x ∈ groupOver (S) a d ↔ ∀ w : Pl,
    similitude (algebraMap F (w.adicCompletion F) a)
      ((extend a (algebraMap F (w.adicCompletion F))).mapMatrix (diagonalForm a d))
      (evalMultiplier w x.1) (evalMatrix w a (adelicPairs a c x)) := by
  change algebraEquation (S) d x.1 x.2 ↔ _
  rw [algebraEquation,local_matrix_eq a c]
  apply forall_congr'
  intro w
  let j := localTensorEntry a c w
  let Y := (evalMatrix w a (adelicPairs a c x)).val
  have hH : j.mapMatrix (matrixOver a d (S)) =
      (extend a (algebraMap F (w.adicCompletion F))).mapMatrix (diagonalForm a d) :=
    Matrix.ext fun k l => local_right a c w (diagonalForm a d k l)
  have hs : j.mapMatrix ((starOver a (S)).toRingHom.mapMatrix x.2.val) =
      (starRingEnd (Coeff w a)).mapMatrix Y :=
    Matrix.ext fun k l => local_star a c w (x.2.val k l)
  have hm : j.mapMatrix ((x.1.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d (S)) =
      algebraMap _ (Coeff w a) (evalMultiplier w x.1) • j.mapMatrix (matrixOver a d (S)) := by
    apply Matrix.ext
    intro k l
    change localTensorEntry a c w ((x.1.val ⊗ₜ[ℚ] (1:E)) * _) = _ * _
    rw [map_mul,local_left]
    rfl
  rw [map_mul,map_mul,hs,hm,hH]
  rfl

end
end ACSP.Picard.Sim.Away.Quadratic
