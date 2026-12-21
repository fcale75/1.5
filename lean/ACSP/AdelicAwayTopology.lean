import ACSP.AdelicTensorTopology

/-! # Topological identification with the group in the Picard tower -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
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
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)
variable (t : ℕ)
local notation "H" => diagonalForm a d

open Topology
variable {X : Type} [TopologicalSpace X]
variable (hc : IsInducing c.equiv)

include hc
set_option maxHeartbeats 1300000

theorem continuous_adelic_coefficients (f : X → (T)) :
    Continuous (fun x => adelicCoefficients a c (f x)) ↔ Continuous f := by
  rw [(IsInducing.induced (coordinates (algebraMap F (A) a))).continuous_iff,
    tensor_coordinates_iff a f]
  simp only [Function.comp_def,adelic_components]
  rw [continuous_prodMk]
  exact and_congr hc.continuous_iff.symm hc.continuous_iff.symm

theorem continuous_adelic_matrix (f : X → Mat (T)) :
    Continuous (fun x => (adelicCoefficients a c).mapMatrix (f x)) ↔ Continuous f := by
  constructor
  · exact fun h => continuous_matrix fun j k =>
      (continuous_adelic_coefficients c hc (fun x => f x j k)).mp (h.matrix_elem j k)
  exact fun h => continuous_matrix fun j k =>
    (continuous_adelic_coefficients c hc (fun x => f x j k)).mpr (h.matrix_elem j k)

theorem continuous_adelic_GL (f : X → (U)) :
    Continuous (fun x => Units.mapEquiv
      (adelicCoefficients a c).mapMatrix.toMulEquiv (f x)) ↔ Continuous f := by
  rw [Units.continuous_iff,Units.continuous_iff]
  exact and_congr (continuous_adelic_matrix c hc (fun x => (f x).val))
    (continuous_adelic_matrix c hc (fun x => ((f x)⁻¹).val))

theorem continuous_adelic_pairs (f : X → (S)ˣ × (U)) :
    Continuous (fun x => adelicPairs a c (f x)) ↔ Continuous f := by
  constructor
  · exact fun h => h.fst.prodMk ((continuous_adelic_GL c hc (fun x => (f x).2)).mp h.snd)
  exact fun h => h.fst.prodMk ((continuous_adelic_GL c hc (fun x => (f x).2)).mpr h.snd)

theorem continuous_pelAway (f : X → pelAway c d t a) :
    Continuous (fun x => pelAwayEquiv c d t a (f x)) ↔ Continuous f := by
  rw [IsEmbedding.subtypeVal.continuous_iff,
    IsEmbedding.subtypeVal.continuous_iff (f := f)]
  exact continuous_adelic_pairs c hc (fun x => (f x).val)

def pelTower (hc : IsInducing c.equiv) :
    pelAway c d t a ≃ₜ* (full t (diagonalForm a d)).T :=
  let e : pelAway c d t a ≃ₜ* awayGroup t (diagonalForm a d) :=
    { toMulEquiv := pelAwayEquiv c d t a
      continuous_toFun := (continuous_pelAway (a := a) c d t hc id).mpr continuous_id
      continuous_invFun := by
        apply (continuous_pelAway c d t hc (pelAwayEquiv c d t a).symm).mp
        simp only [MulEquiv.apply_symm_apply]
        exact continuous_id }
  e.trans (awayEquiv t (diagonalForm a d))

theorem pelTower_diagonal (g : GU (H)) :
    pelTower (a := a) c d t hc (pelDiagonal c d t a g) = (full t (H)).diag g := by
  change awayEquiv t (H) (pelAwayEquiv c d t a (pelDiagonal c d t a g)) = _
  rw [pelDiagonal_agrees,away_diagonal]

end
end ACSP.Picard.Sim.Away.Quadratic
