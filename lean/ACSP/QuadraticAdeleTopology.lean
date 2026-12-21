import ACSP.QuadraticBlockTopology

/-! # The group away from t with the finite adele topology in the two coefficients -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))
open Topology

omit [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] in
theorem continuous_toBlocks {X : Type} [TopologicalSpace X] (f : X → Raw a) :
    Continuous (fun x => toBlocks a (f x)) ↔ Continuous f := by
  constructor
  · intro h
    exact h.fst.prodMk ((continuous_onGL α (fun x => (f x).2)).mp h.snd)
  intro h
  exact h.fst.prodMk ((continuous_onGL α (fun x => (f x).2)).mpr h.snd)

theorem continuous_asBlocks {X : Type} [TopologicalSpace X] (f : X → awayGroup t H) :
    Continuous (fun x => asBlocks t H (f x)) ↔ Continuous f := by
  rw [IsEmbedding.subtypeVal.continuous_iff,
    IsEmbedding.subtypeVal.continuous_iff (f := f)]
  exact continuous_toBlocks (fun x => (f x).val)

def awayEquiv : (awayGroup t H) ≃ₜ* (full t H).T where
  toMulEquiv := MulEquiv.ofBijective (asBlocks t H) (asBlocks_bijective t H)
  continuous_toFun := (continuous_asBlocks t H id).mpr continuous_id
  continuous_invFun := by
    let e := MulEquiv.ofBijective (asBlocks t H) (asBlocks_bijective t H)
    apply (continuous_asBlocks t H e.symm).mp
    change Continuous (fun x => e (e.symm x))
    simp only [MulEquiv.apply_symm_apply]
    exact continuous_id

def diagonalAway : GU H →* awayGroup t H :=
  (awayEquiv t H).symm.toMulEquiv.toMonoidHom.comp (full t H).diag

theorem away_diagonal (g : GU H) :
    awayEquiv t H (diagonalAway t H g) = (full t H).diag g :=
  (awayEquiv t H).apply_symm_apply _

theorem diagonal_multiplier (g : GU H) (u : P) (hu : (t : 𝓞 ℚ) ∉ u.asIdeal) :
    (diagonalAway t H g).val.1.val u = algebraMap ℚ (u.adicCompletion ℚ) g.val.1.val := by
  have h := congrArg (fun x : (full t H).T => x.val.1.val u) (away_diagonal t H g)
  exact h.trans (scalar_other u hu g.val.1)

theorem diagonal_matrix (g : GU H) (hv : (t : 𝓞 F) ∉ v.asIdeal) :
    (evalMatrix v a (diagonalAway t H g).val).val =
      (extend a (i)).mapMatrix g.val.2.val := by
  have e : toBlocks a (diagonalAway t H g).val = points t a g.val :=
    congrArg Subtype.val (away_diagonal t H g)
  have h := entries v hv g.val
  rw [← e,at_blocks] at h
  apply Matrix.map_injective (block_injective (i a))
  exact h.trans (Matrix.ext fun j k => (extend_block a (i) (g.val.2.val j k)).symm)

end
end ACSP.Picard.Sim.Away.Quadratic
