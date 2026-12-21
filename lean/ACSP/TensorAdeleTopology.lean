import ACSP.AdelicFactorMaps

/-! # Continuity of projection and extension by zero for the quadratic coefficient algebra -/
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

open Auxiliary

def padicFunctional (l : E →ₗ[ℚ] ℚ) : (D) →ₗ[k] k :=
  (Algebra.TensorProduct.rid ℚ k k).toLinearMap.comp (l.baseChange k)

omit [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem padicFunctional_tmul (l : E →ₗ[ℚ] ℚ) (s : k) (x : E) :
    padicFunctional t a l (s ⊗ₜ[ℚ] x) = l x • s := by
  unfold padicFunctional
  rw [LinearMap.comp_apply,LinearMap.baseChange_tmul]
  change Algebra.TensorProduct.rid ℚ k k _ = _
  rw [Algebra.TensorProduct.rid_tmul]

theorem tensorInclude_continuous : Continuous (tensorInclude t a) := by
  rw [continuous_tensor_iff]
  intro l
  have eq (z : D) :
      adelicFunctional l (tensorInclude t a z) = auxInclude t (padicFunctional t a l z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul x y =>
      rw [tensorInclude_tmul,adelicFunctional_tmul,padicFunctional_tmul,map_smul]
  simp only [eq]
  exact (auxInclude_continuous t).comp
    (IsModuleTopology.continuous_of_linearMap (padicFunctional t a l))

theorem projection_tensor_continuous (st : SplitAt E t) : Continuous (π) := by
  rw [continuous_split_tensor st.count]
  intro τ
  let b := Module.finBasis ℚ E
  let f := atEmbedding (K := k) (a := a) k st.count τ
  have eq (z : T) : f (π z) =
      ∑ i, τ (b i) * auxProjection t (adelicFunctional (b.coord i) z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add,hx,hy,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_add,map_add,mul_add]
    | tmul x y =>
      unfold f
      rw [onTensor_tmul,at_tensor,smul_eq_mul]
      conv_lhs => rw [← b.sum_repr y,map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [adelicFunctional_tmul,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,
        AlgHom.commutes,AlgHom.commutes]
      change algebraMap ℚ k (b.repr y i) * τ (b i) * auxProjection t x =
        τ (b i) * (algebraMap ℚ k (b.repr y i) * auxProjection t x)
      ring
  change Continuous fun z => f (π z)
  simp only [eq]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((auxProjection_continuous t).comp
      ((continuous_tensor_iff (K := E) id).mp continuous_id (b.coord i)))

theorem scalar_replace_continuous : Continuous (fun z : (S) × k =>
    (scalarFactors t).replace z.1 z.2) :=
  continuous_fst.add ((auxInclude_continuous t).comp
    (continuous_snd.sub ((auxProjection_continuous t).comp continuous_fst)))

theorem tensor_replace_continuous (c : AdelicBase F) (st : SplitAt E t) :
    Continuous (fun z : (T) × (D) => (tensorFactors t a c).replace z.1 z.2) := by
  let _ : IsTopologicalAddGroup (D) := IsModuleTopology.isTopologicalAddGroup k _
  rw [continuous_tensor_iff]
  intro l
  have h : Continuous (adelicFunctional l) := (continuous_tensor_iff (K := E) id).mp continuous_id l
  change Continuous (fun z : (T) × (D) => adelicFunctional l
    (z.1 + tensorInclude t a (z.2 - π z.1)))
  simp only [map_add]
  exact (h.comp continuous_fst).add (h.comp ((tensorInclude_continuous t a).comp
    (continuous_snd.sub ((projection_tensor_continuous t a st).comp continuous_fst))))

end
end ACSP.Picard.Sim.Away.Quadratic

