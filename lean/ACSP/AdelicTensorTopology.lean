import ACSP.AdelicAwayDiagonal

/-! # Topology on the finite adelic tensor product

Use every rational linear functional as a coordinate. The comparison for F
then suffices for E. No choice of integral basis of E is needed. -/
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

open Topology
variable {X : Type} [TopologicalSpace X]

section Coordinates
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def adelicFunctional (l : K →ₗ[ℚ] ℚ) : (S) ⊗[ℚ] K →ₗ[S] (S) :=
  (Algebra.TensorProduct.rid ℚ (S) (S)).toLinearMap.comp (l.baseChange (S))

theorem adelicFunctional_tmul (l : K →ₗ[ℚ] ℚ) (s : S) (x : K) :
    adelicFunctional l (s ⊗ₜ[ℚ] x) = l x • s := by
  unfold adelicFunctional
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul]
  change Algebra.TensorProduct.rid ℚ (S) (S) _ = _
  rw [Algebra.TensorProduct.rid_tmul]

def tensorCoordinates (z : (S) ⊗[ℚ] K) (l : K →ₗ[ℚ] ℚ) := adelicFunctional l z

scoped instance tensorTopology (K : Type) [Field K] [NumberField K] :
    TopologicalSpace ((S) ⊗[ℚ] K) :=
  TopologicalSpace.induced (tensorCoordinates (K := K)) inferInstance

theorem continuous_tensor_iff (f : X → (S) ⊗[ℚ] K) :
    Continuous f ↔ ∀ l : K →ₗ[ℚ] ℚ, Continuous (fun x => adelicFunctional l (f x)) := by
  rw [(IsInducing.induced (tensorCoordinates (K := K))).continuous_iff,continuous_pi_iff]
  rfl

theorem continuous_tensor_map (u : K →ₗ[ℚ] L) :
    Continuous (u.baseChange (S)) := by
  rw [continuous_tensor_iff]
  intro l
  have h (z : (S) ⊗[ℚ] K) :
      adelicFunctional l (u.baseChange (S) z) = adelicFunctional (l.comp u) z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul s x => rw [LinearMap.baseChange_tmul,adelicFunctional_tmul,adelicFunctional_tmul]; rfl
  simp only [h]
  exact (continuous_tensor_iff (K := K) id).mp continuous_id (l.comp u)

theorem continuous_tensor_add (f g : X → (S) ⊗[ℚ] K) (h : Continuous f) (k : Continuous g) :
    Continuous (fun x => f x + g x) := by
  rw [continuous_tensor_iff]
  intro l
  simp only [map_add]
  exact ((continuous_tensor_iff f).mp h l).add ((continuous_tensor_iff g).mp k l)
end Coordinates

variable (c : AdelicBase F)
local notation "R" => LinearMap.restrictScalars ℚ (QuadraticAlgebra.reₗ a 0)
local notation "I" => LinearMap.restrictScalars ℚ (QuadraticAlgebra.imₗ a 0)
local notation "B" => 𝔸ᶠ[ℚ] ⊗[ℚ] F
local notation "δ" => (QuadraticAlgebra.omega : E)

def coeffInclusion (b : E) : F →ₗ[ℚ] (E) :=
  (Algebra.lmul ℚ (E) b).comp (IsScalarTower.toAlgHom ℚ F (E)).toLinearMap

theorem tensor_components (z : T) :
    z = (coeffInclusion a 1).baseChange (S) ((R).baseChange (S) z) +
        (coeffInclusion a δ).baseChange (S) ((I).baseChange (S) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm,← hx,← hy]
  | tmul s z =>
    simp only [LinearMap.baseChange_tmul]
    change s ⊗ₜ[ℚ] z = s ⊗ₜ[ℚ] ((1:E) * algebraMap F (E) z.re) +
      s ⊗ₜ[ℚ] (δ * algebraMap F (E) z.im)
    rw [one_mul,mul_comm,← TensorProduct.tmul_add,← Algebra.smul_def,
        ← QuadraticAlgebra.mk_eq_add_smul_omega]

theorem tensor_coordinates_iff (f : X → (T)) :
    Continuous f ↔ Continuous (fun x => (R).baseChange (S) (f x)) ∧
      Continuous (fun x => (I).baseChange (S) (f x)) := by
  refine ⟨fun h => ⟨(continuous_tensor_map (R)).comp h,(continuous_tensor_map (I)).comp h⟩,?_⟩
  rintro ⟨hr,hi⟩
  have h := continuous_tensor_add _ _ ((continuous_tensor_map (coeffInclusion a 1)).comp hr)
    ((continuous_tensor_map (coeffInclusion a δ)).comp hi)
  simp only [Function.comp_apply,← tensor_components] at h
  exact h

theorem adelic_components (z : T) :
    coordinates (algebraMap F (A) a) (adelicCoefficients a c z) =
      (c.equiv ((R).baseChange (S) z),c.equiv ((I).baseChange (S) z)) := by
  obtain ⟨x,y,rfl⟩ := quadratic_expansion a z
  have h (u : F →ₗ[ℚ] (E)) (l : E →ₗ[ℚ] F) (b : F) (hl : ∀ z, l (u z) = b * z)
      (w : B) : l.baseChange (S) (u.baseChange (S) w) =
        ((1:S) ⊗ₜ[ℚ] b) * w := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,mul_add]
    | tmul s z => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,hl,
        Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  have k (b : E) (w : B) :
      (coeffInclusion a b).baseChange (S) w = baseInclusion a (S) w * ((1:S) ⊗ₜ[ℚ] b) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy,map_add,add_mul]
    | tmul s z =>
      rw [LinearMap.baseChange_tmul,baseInclusion,Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one]
      change s ⊗ₜ[ℚ] (b * algebraMap F (E) z) = _
      rw [mul_comm]; rfl
  have k1 := k 1 x
  rw [← Algebra.TensorProduct.one_def,mul_one] at k1
  change coordinates _ (compareTensor a c.equiv _) = _
  rw [compare_pair a c.equiv c.right,← k1,← k δ y,map_add ((R).baseChange (S)),
    map_add ((I).baseChange (S))]
  rw [h (coeffInclusion a 1) (R) 1 (by intro z; simp [coeffInclusion]),
    h (coeffInclusion a δ) (R) 0 (by intro z; simp [coeffInclusion]),
    h (coeffInclusion a 1) (I) 0 (by intro z; simp [coeffInclusion]),
    h (coeffInclusion a δ) (I) 1 (by intro z; simp [coeffInclusion])]
  simp only [← Algebra.TensorProduct.one_def,TensorProduct.tmul_zero,one_mul,zero_mul,add_zero,
    zero_add]
  rfl

end
end ACSP.Picard.Sim.Away.Quadratic
