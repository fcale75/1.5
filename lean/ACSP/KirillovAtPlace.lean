import ACSP.KirillovFromMultiplicity
import ACSP.WhittakerComparison
import ACSP.SphericalValuation
import ACSP.PrimitiveTraceCharacter
import ACSP.CompletionNormIndex

/-! # The local realization for an infinite dimensional factor of a cusp form -/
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

theorem GLFactor.kirillov (π : GLFactor v) (inf : ¬ FiniteDimensional ℂ π.V)
    {ψ : (K) →+ Additive ℂˣ} (prim : PrimitiveLocal (v := v) (k := ℂ) ψ)
    (unique : multiplicityOne π.act ψ) : ∃ (p : (K)ˣ) (M : Model π.act p), M.ψ = ψ := by
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) (K)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → (K)))
  have : TotallyDisconnectedSpace (GL₂) := ⟨isTotallyDisconnected_of_image
    Units.continuous_val.continuousOn Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (K)) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → (K)))
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (K))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace (GL₂) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  obtain ⟨p,hp⟩ := Standard.exists_uniformizer (F := F) v
  refine ⟨p,model_of_multiplicity π.smooth π.admissible π.simple inf (below_prime v).ne_zero
    (LocalIndex.small_prime v) ?_ ?_ ?_ ?_ unique⟩
  · apply Valued.toNormedField.norm_lt_one_iff.mpr
    rw [hp,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
    decide
  · intro a
    obtain ⟨n,u,hu,hi,e⟩ := Norms.generator_uniformizer p hp a
    refine ⟨n,u,le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr hu) ?_,e⟩
    have h : ‖(u⁻¹).val‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr hi
    rw [Units.val_inv_eq_inv_val,norm_inv,inv_le_one₀ (norm_pos_iff.mpr u.ne_zero)] at h
    exact h
  · exact fun t ht => prim.1 t (Valued.toNormedField.norm_le_one_iff.mp ht)
  obtain ⟨z,hz,nz⟩ := prim.2
  have a : Valued.v (z*p.val) = 1 := by
    rw [map_mul,hz,hp,← WithZero.exp_add,add_neg_cancel,WithZero.exp_zero]
  refine ⟨z,?_,nz⟩
  rw [← norm_mul]
  exact le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr a.le)
    (le_of_not_gt fun h => (Valued.toNormedField.norm_lt_one_iff.mp h).ne a)

end
end ACSP.LocalGroups
