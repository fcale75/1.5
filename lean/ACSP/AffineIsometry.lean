import ACSP.DenseIsometry
import ACSP.SingleComponent

/-!
# Rational isometries depending affinely on a scalar

Check continuity and integrality on the columns. This allows the
individual local action of every rational transvection to be isolated.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v

variable (g : F → (B.hermitian d).group)
    (aff : ∀ (t : F) y i, (g t).val y i =
      (g 0).val y i + algebraMap F D t * ((g 1).val y i - (g 0).val y i))

include aff in
theorem affine_column (t : F) (i j : I) :
    let f := fun b => (T.model v (T.loc v (g b))).val (Pi.basisFun A I i) j
    f t = f 0 + algebraMap K A ((σ) t) * (f 1 - f 0) := by
  dsimp only
  rw [← basis_map (B.toLocal (σ)) i]
  simp only [T.loc_apply,localGroup,extendGroup_point,Function.comp_apply]
  rw [aff t,map_add,map_mul,map_sub,B.local_scalar]

private theorem scalar_ct {E L : Type} [NontriviallyNormedField E] [NormedRing L]
    [NormedAlgebra E L] : Continuous (algebraMap E L) := continuous_algebraMap _ _

include aff in
theorem affine_tendsto (t : F) :
    Tendsto (fun b => T.loc v (g b)) (comap (σ) (𝓝 ((σ) t))) (𝓝 (T.loc v (g t))) := by
  apply (T.topology v).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro y
  apply tendsto_pi_nhds.mpr
  intro j
  have col (i : I) :
      let f := fun b => (T.model v (T.loc v (g b))).val (Pi.basisFun A I i) j
      Tendsto f (comap (σ) (𝓝 ((σ) t))) (𝓝 (f t)) := by
    intro f
    rw [show f = (fun b => f 0 + algebraMap K A ((σ) b) * (f 1 - f 0)) from
      funext fun b => T.affine_column v g aff b i j]
    have ct : Continuous (algebraMap K A) := scalar_ct (E := K) (L := A)
    exact tendsto_const_nhds.add (((ct.tendsto _).comp tendsto_comap).mul tendsto_const_nhds)
  change Tendsto (fun b => (T.model v (T.loc v (g b))).val y j) _
    (𝓝 ((T.model v (T.loc v (g t))).val y j))
  rw [← basis_expand y]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (col i)

include aff in
theorem affine_integral : ∀ᶠ w : Pl in cofinite, ∀ t : F,
    algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
    T.integral w (T.loc w (g t)) := by
  filter_upwards [T.rational_integral (g 0),T.rational_integral (g 1),
    IntegralCoefficients.ring_almost_everywhere B] with w z o mul
  intro t ht i j
  have ec := T.affine_column w g aff t i j
  dsimp only at ec
  rw [ec]
  have sub : integralCoefficients B w
      ((T.model w (T.loc w (g 1))).val (Pi.basisFun (B.completed w) I i) j -
       (T.model w (T.loc w (g 0))).val (Pi.basisFun (B.completed w) I i) j) := by
    obtain ⟨a,b,c,d⟩ := o i j
    obtain ⟨u,v,x,y⟩ := z i j
    exact ⟨sub_mem a u,sub_mem b v,sub_mem c x,sub_mem d y⟩
  exact IntegralCoefficients.add B w _ (z i j) _ (mul _ (integral_scalar B w ht) _ sub)

include aff in
theorem affine_single (std : T.standard) (zero : g 0 = 1) (inv : ∀ t, (g t)⁻¹ = g (-t)) :
    (M.factor v).incl (T.loc v (g 1)) ∈ adelic (T.diagonal std) ⊤ := by
  have good : ∀ᶠ w : Pl in cofinite, ∀ t : F,
      algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
      T.loc w (g t) ∈ M.K w := by
    filter_upwards [std,T.affine_integral g aff] with w order integ
    intro t ht
    refine (order _).mpr ⟨integ t ht,?_⟩
    rw [← map_inv,inv]
    exact integ _ (by rw [map_neg]; exact neg_mem ht)
  have h := single_component (fun t => T.diagonal std (g t))
    (by rw [zero,map_one]) (fun w => T.affine_tendsto w g aff) good v
  exact closure_mono (show Set.range (fun t => T.diagonal std (g t)) ⊆
    (Subgroup.map (T.diagonal std) ⊤ : Set M.H) from by
      rintro _ ⟨b,rfl⟩
      exact ⟨_,trivial,rfl⟩) h

end IsometryFactors
end
end ACSP.Arithmetic
