import ACSP.PolynomialEntries

/-! # Strong approximation along polynomial families in any rational subgroup -/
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
    (poly : ∀ (y : I → D) j, PolynomialEntry (fun t => (g t).val y j))

include poly in
theorem polynomial_tendsto (t : F) :
    Tendsto (fun b => T.loc v (g b)) (comap (σ) (𝓝 ((σ) t))) (𝓝 (T.loc v (g t))) := by
  apply (T.topology v).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro y
  apply tendsto_pi_nhds.mpr
  intro j
  have col (i : I) :
      let f := fun b => (T.model v (T.loc v (g b))).val (Pi.basisFun A I i) j
      Tendsto f (comap (σ) (𝓝 ((σ) t))) (𝓝 (f t)) := by
    dsimp only
    rw [← basis_map (B.toLocal (σ)) i]
    simp only [T.loc_apply,localGroup,extendGroup_point,Function.comp_apply]
    exact (poly (Pi.basisFun D I i) j).tendsto B v t
  change Tendsto (fun b => (T.model v (T.loc v (g b))).val y j) _
    (𝓝 ((T.model v (T.loc v (g t))).val y j))
  rw [← basis_expand y]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (col i)

include poly in
theorem polynomial_integral : ∀ᶠ w : Pl in cofinite, ∀ t : F,
    algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
    T.integral w (T.loc w (g t)) := by
  have h : ∀ᶠ w : Pl in cofinite, ∀ i j, ∀ t : F,
      algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
      integralCoefficients B w (B.toLocal (algebraMap F (w.adicCompletion F))
        ((g t).val (Pi.basisFun D I i) j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (poly (Pi.basisFun D I i) j).integral B
  filter_upwards [h] with w hw
  intro t ht i j
  rw [T.loc_apply,← basis_map (B.toLocal (algebraMap F (w.adicCompletion F))) i,
    localGroup,extendGroup_point]
  exact hw i j t ht

include poly in
theorem polynomial_single (std : T.standard) (zero : g 0 = 1) (inv : ∀ t, (g t)⁻¹ = g (-t))
    {R : Subgroup (B.hermitian d).group} (mem : ∀ b, g b ∈ R) :
    (M.factor v).incl (T.loc v (g 1)) ∈ adelic (T.diagonal std) R := by
  have good : ∀ᶠ w : Pl in cofinite, ∀ t : F,
      algebraMap F (w.adicCompletion F) t ∈ w.adicCompletionIntegers F →
      T.loc w (g t) ∈ M.K w := by
    filter_upwards [std,T.polynomial_integral g poly] with w order integ
    intro t ht
    refine (order _).mpr ⟨integ t ht,?_⟩
    rw [← map_inv,inv]
    exact integ _ (by rw [map_neg]; exact neg_mem ht)
  have h := single_component (fun t => T.diagonal std (g t))
    (by rw [zero,map_one]) (fun w => T.polynomial_tendsto w g poly) good v
  exact closure_mono (show Set.range (fun t => T.diagonal std (g t)) ⊆
    (Subgroup.map (T.diagonal std) R : Set M.H) from by
      rintro _ ⟨b,rfl⟩
      exact ⟨_,mem b,rfl⟩) h

end IsometryFactors
end
end ACSP.Arithmetic
