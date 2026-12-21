import ACSP.SplitApproximation
import Mathlib.FieldTheory.Galois.Basic

/-!
# The two embeddings above each split place

Fix an embedding of the base field into the rational local field.
Splitting over the rationals implies splitting over this base as
well. In degree two the embeddings are exchanged by conjugation.
-/
namespace ACSP.Auxiliary
open Polynomial Module
variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] {t : ℕ} [Fact t.Prime] [Algebra F ℚ_[t]]

theorem SplitAt.relative (s : SplitAt K t) (x : K) :
    ((minpoly F x).map (algebraMap F ℚ_[t])).Splits := by
  have h := s x
  rw [IsScalarTower.algebraMap_eq ℚ F ℚ_[t],← map_map] at h
  exact h.of_dvd (map_ne_zero (map_ne_zero (minpoly.ne_zero_of_finite ℚ x)))
    (Polynomial.map_dvd _ (minpoly.dvd_map_of_isScalarTower ℚ F x))

theorem SplitAt.relative_count (s : SplitAt K t) :
    Fintype.card (K →ₐ[F] ℚ_[t]) = finrank F K :=
  AlgHom.card_of_splits F K _ (s.relative (F := F))

variable [Algebra.IsQuadraticExtension F K]

theorem conjugation_exists (F K : Type*) [Field F] [Field K] [CharZero F]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] :
    ∃! τ : K ≃ₐ[F] K, τ ≠ 1 := by
  rw [← Nat.card_eq_two_iff',IsGalois.card_aut_eq_finrank,
    Algebra.IsQuadraticExtension.finrank_eq_two]

omit [NumberField K] in
theorem square_conjugation (τ : K ≃ₐ[F] K) (ne : τ ≠ 1) (x : K) :
    τ (τ x) = x := by
  have eq : τ = τ⁻¹ := (conjugation_exists F K).unique ne (inv_ne_one.mpr ne)
  exact (congrArg (fun f : K ≃ₐ[F] K => f (τ x)) eq).trans (τ.symm_apply_apply x)

theorem SplitAt.two_extensions (s : SplitAt K t) (τ : K ≃ₐ[F] K) (ne : τ ≠ 1) :
    ∃ σ : K →ₐ[F] ℚ_[t], σ ≠ σ.comp τ.toAlgHom ∧
      ∀ ρ : K →ₐ[F] ℚ_[t], ρ = σ ∨ ρ = σ.comp τ.toAlgHom := by
  have card : Nat.card (K →ₐ[F] ℚ_[t]) = 2 := by
    rw [← Fintype.card_eq_nat_card,s.relative_count,Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨σ,_,_,_⟩ := Nat.card_eq_two_iff.mp card
  have diff : σ.comp τ.toAlgHom ≠ σ := by
    intro e
    apply ne
    ext x
    exact σ.injective (DFunLike.congr_fun e x)
  refine ⟨σ,diff.symm,fun ρ => or_iff_not_imp_left.mpr fun h => ?_⟩
  exact ((Nat.card_eq_two_iff' σ).mp card).unique h diff

end ACSP.Auxiliary
