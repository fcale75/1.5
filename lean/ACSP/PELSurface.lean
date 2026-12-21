import ACSP.PELPolarization

/-! # The Hodge decomposition at the real places of a unitary surface -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Hermitian.QuaternionModel NegativeLines QuadraticAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)

open Inversion.Index Module

include ha in
theorem diagonal_polarized (σ : F →+* ℝ) : Polarized (diagonalForm a d) := by
  let b := Module.finBasis ℚ F
  choose φ ex pos using fun j => positive_extension ha (real b j)
  exact polarization ha d b φ ex pos σ

variable {J : Type} [Fintype J] (b : Basis J ℚ F)

/-- The infinitesimal variations of the negative coordinate spaces. -/
abbrev Variations := (j : J) →
  ({i : Fin 3 // real b j (d i).val < 0} → ℂ) →ₗ[ℂ]
    ({i : Fin 3 // 0 < real b j (d i).val} → ℂ)

theorem variations_dimension (σ : F →+* ℝ) (neg : σ (d 0).val < 0)
    (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) :
    finrank ℂ (Variations d b) = 2 := by
  classical
  obtain ⟨s,hs⟩ := (Inversion.Index.real_bijective b).2 σ
  unfold Variations
  rw [finrank_pi_fintype,Finset.sum_eq_single s]
  · have left : (fun i => real b s (d i).val < 0) = (fun i => i = 0) := by
      funext i
      rw [hs]
      by_cases h : i = 0
      · simp [h,neg]
      simp [h,not_lt.mpr (pos i h).le]
    have right : (fun i => 0 < real b s (d i).val) = (fun i => i ≠ 0) := by
      funext i
      rw [hs]
      by_cases h : i = 0
      · simp [h,not_lt.mpr neg.le]
      simp [h,pos i h]
    rw [finrank_linearMap,finrank_pi,finrank_pi]
    have count (p q : Fin 3 → Prop) [DecidablePred p] [DecidablePred q] (h : p = q) :
        Fintype.card (Subtype p) = Fintype.card (Subtype q) :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by rw [h]))
    rw [count _ _ left,count _ _ right]
    decide
  · intro j _ ne
    have h : real b j ≠ σ := fun eq => ne ((Inversion.Index.real_bijective b).1 (eq.trans hs.symm))
    have : IsEmpty {i : Fin 3 // real b j (d i).val < 0} :=
      ⟨fun i => (not_lt.mpr (other _ h i.val).le) i.property⟩
    rw [finrank_linearMap,finrank_pi,Fintype.card_eq_zero,zero_mul]
  simp

end
end ACSP.Picard.Sim.PEL
