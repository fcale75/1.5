import ACSP.QuadraticAdeleTopology
import ACSP.PELFunctor

/-! # Extending the base field adelic comparison to the quadratic algebra

Carry a comparison S ⊗ F ≃ A to S ⊗ E by working in the basis 1, ω.
This does not require either adelic ring to be a field. -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] (a : F)
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {S A : Type} [CommRing S] [Algebra ℚ S] [CommRing A] [Algebra F A]
local notation "T" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "D" => QuadraticAlgebra A (algebraMap F A a) 0
local notation "δ" => (QuadraticAlgebra.omega : E)
local notation "ω" => (QuadraticAlgebra.omega : D)
variable (e : S ⊗[ℚ] F ≃+* A) (he : ∀ x : F, e ((1:S) ⊗ₜ[ℚ] x) = algebraMap F A x)

def baseInclusion (S : Type) [CommRing S] [Algebra ℚ S] :
    S ⊗[ℚ] F →ₐ[S] S ⊗[ℚ] (E) :=
  Algebra.TensorProduct.map (AlgHom.id S S) (IsScalarTower.toAlgHom ℚ F (E))

theorem quadratic_expansion (z : T) :
    ∃ x y : S ⊗[ℚ] F, z = baseInclusion a S x +
      baseInclusion a S y * ((1:S) ⊗ₜ[ℚ] δ) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    obtain ⟨x,y,rfl⟩ := hu
    obtain ⟨w,t,rfl⟩ := hv
    exact ⟨x+w,y+t,by rw [map_add,map_add,add_mul,add_add_add_comm]⟩
  | tmul s z =>
    refine ⟨s ⊗ₜ[ℚ] z.re,s ⊗ₜ[ℚ] z.im,?_⟩
    rw [baseInclusion,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,mul_one]
    change s ⊗ₜ[ℚ] z = s ⊗ₜ[ℚ] (algebraMap F (E) z.re) +
      s ⊗ₜ[ℚ] (algebraMap F (E) z.im * δ)
    rw [← TensorProduct.tmul_add,← Algebra.smul_def,← QuadraticAlgebra.mk_eq_add_smul_omega]

def compareTensor : (T) →+* (D) :=
  let i := (algebraMap A (D)).comp (e.toRingHom.comp
    (Algebra.TensorProduct.includeLeft : S →ₐ[ℚ] S ⊗[ℚ] F).toRingHom)
  letI : Algebra ℚ (D) := (i.comp (algebraMap ℚ S)).toAlgebra
  (Algebra.TensorProduct.lift i.toRatAlgHom (extend a (algebraMap F A)).toRatAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom

theorem compare_tmul (s : S) (z : E) :
    compareTensor a e (s ⊗ₜ[ℚ] z) = algebraMap A (D) (e (s ⊗ₜ[ℚ] (1:F))) *
      extend a (algebraMap F A) z := by
  unfold compareTensor
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  rfl

include he in
theorem compare_base (x : S ⊗[ℚ] F) :
    compareTensor a e (baseInclusion a S x) = algebraMap A (D) (e x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul s x =>
    rw [baseInclusion,Algebra.TensorProduct.map_tmul,compare_tmul]
    have h : extend a (algebraMap F A) (algebraMap F (E) x) =
        algebraMap A (D) (algebraMap F A x) := by ext <;> simp [extend]
    change algebraMap A (D) (e (s ⊗ₜ[ℚ] (1:F))) *
      extend a (algebraMap F A) (algebraMap F (E) x) = _
    rw [h,← he x,← map_mul,← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem compare_right (z : E) :
    compareTensor a e ((1:S) ⊗ₜ[ℚ] z) = extend a (algebraMap F A) z := by
  rw [compare_tmul,← Algebra.TensorProduct.one_def,map_one,map_one,one_mul]

include he in
theorem compare_pair (x y : S ⊗[ℚ] F) :
    compareTensor a e (baseInclusion a S x + baseInclusion a S y * ((1:S) ⊗ₜ[ℚ] δ)) =
      (⟨e x,e y⟩ : D) := by
  have h : extend a (algebraMap F A) δ = ω := by ext <;> simp [extend]
  rw [map_add,map_mul,compare_base a e he,compare_base a e he,compare_right,h,
      ← Algebra.smul_def,← QuadraticAlgebra.mk_eq_add_smul_omega]

include he in
theorem compare_bijective : Function.Bijective (compareTensor a e) := by
  constructor
  · intro u v huv
    obtain ⟨x,y,rfl⟩ := quadratic_expansion a u
    obtain ⟨w,t,rfl⟩ := quadratic_expansion a v
    rw [compare_pair a e he,compare_pair a e he] at huv
    rw [e.injective (congrArg QuadraticAlgebra.re huv),e.injective (congrArg QuadraticAlgebra.im huv)]
  rintro ⟨x,y⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  exact ⟨_,compare_pair a e he u v⟩

theorem compare_star (z : T) :
    compareTensor a e (starOver a S z) = star (compareTensor a e z) := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,star_add]
  | tmul s z =>
    rw [starOver,Algebra.TensorProduct.map_tmul]
    change compareTensor a e (s ⊗ₜ[ℚ] star z) = _
    rw [compare_tmul,compare_tmul]
    ext <;> simp [extend]

end
end ACSP.Picard.Sim.Away.Quadratic
