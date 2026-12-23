import ACSP.WhittakerMultiplicityOne
import ACSP.SplitEpsilon

/-! # From epsilon matching to the split conductor without a genericity hypothesis -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2



open ClassSet.Kirillov
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "GL₂" => GL (Fin 2) (K)

theorem GLFactor.whittaker_unique (π : GLFactor v)
    {ψ : (K) →+ Additive ℂˣ} (prim : PrimitiveLocal (v := v) (k := ℂ) ψ) :
    multiplicityOne π.act ψ := by
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) (K)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → (K)))
  have : TotallyDisconnectedSpace (GL₂) := ⟨isTotallyDisconnected_of_image
    Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (K)) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → (K)))
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace (GL₂) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  refine Kirillov.whittaker_unique π.smooth π.admissible π.simple
    (fun a h => prim.1 a (Valued.toNormedField.norm_le_one_iff.mp h)) ?_
  intro a h
  apply Valued.toNormedField.norm_le_one_iff.mpr
  by_contra! big
  obtain ⟨z,hz,ne⟩ := prim.2
  have pos : 0 < Valued.v a := zero_lt_one.trans big
  have nz : a ≠ 0 := fun e => pos.ne' (by rw [e,map_zero])
  have small : ‖z/a‖ ≤ 1 := by
    apply Valued.toNormedField.norm_le_one_iff.mpr
    rw [map_div₀,div_le_iff₀ pos,one_mul,hz,← WithZero.exp_log pos.ne',WithZero.exp_le_exp]
    rw [← WithZero.exp_log pos.ne',← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp] at big
    omega
  exact ne (by simpa only [div_mul_cancel₀ _ nz] using h _ small)

theorem GLFactor.kirillov_model (π : GLFactor v) (inf : ¬ FiniteDimensional ℂ π.V)
    {ψ : (K) →+ Additive ℂˣ} (prim : PrimitiveLocal (v := v) (k := ℂ) ψ) :
    ∃ (p : (K)ˣ) (M : Model π.act p), M.ψ = ψ :=
  π.kirillov inf prim (π.whittaker_unique prim)

theorem SplitEpsilon.whittaker {forms : Set (FiniteFactors F)} {ll : Correspondence F}
    (h : SplitEpsilon forms ll) : WhittakerComparison forms ll :=
  h.comparison fun π _ v _ _ prim => (π v).whittaker_unique prim

theorem SplitEpsilon.conductors {forms : Set (FiniteFactors F)} {ll : Correspondence F}
    (h : SplitEpsilon forms ll) :
    ∃ a : Conductors F, NewvectorLevels forms a ∧ LocalConductors forms ll a :=
  h.whittaker.conductors

end
end ACSP.LocalGroups
