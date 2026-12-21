import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# A rational trace-dual basis after completion at a single place

Distinct embeddings give orthogonal rows when the columns for the
two evaluations are taken from mutually dual bases. Local embeddings
remain distinct on the dense global field. The rational dual bases
therefore give a reconstruction formula over the local field even
when their length exceeds its local degree.
-/
namespace ACSP.Hermitian.TraceProjection
open Module Matrix
noncomputable section
open scoped Classical

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]

theorem rows (b : Basis I ℚ F) {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (σ τ : F →ₐ[ℚ] E) :
    ∑ i, σ (b.traceDual i) * τ (b i) = if σ = τ then 1 else 0 := by
  let e : I ≃ (F →ₐ[ℚ] E) :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (AlgHom.card ℚ F E).symm)
  let X : Matrix I I E := of fun i j => e i (b.traceDual j)
  let Y : Matrix I I E := of fun i j => e j (b i)
  have eq : Y * X = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = ∑ φ : F →ₐ[ℚ] E, φ (b i * b.traceDual j) :=
        Fintype.sum_equiv e _ _ (fun l => (map_mul (e l) _ _).symm)
      _ = _ := by
        rw [← trace_eq_sum_embeddings E, b.trace_mul_traceDual]
        split <;> simp
  obtain ⟨i,rfl⟩ := e.surjective σ
  obtain ⟨j,rfl⟩ := e.surjective τ
  have h := congrArg (fun A : Matrix I I E => A i j) (mul_eq_one_comm.mp eq)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [e.injective.eq_iff]
  by_cases h' : i = j
  · rw [ite_eq_left h'] at h ⊢
    exact h
  · rw [ite_eq_right h'] at h ⊢
    exact h

variable {K P : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NontriviallyNormedField P] [CharZero P] [Algebra K P] [ContinuousSMul K P]
    [FiniteDimensional K P]

theorem reconstruct (b : Basis I ℚ F) (ι : F →+* P) (dense : DenseRange ι) (x : P) :
    ∑ i, ι (b.traceDual i) * algebraMap K P (Algebra.trace K P (x * ι (b i))) = x := by
  let ρ : P →ₐ[K] (AlgebraicClosure P) := Algebra.algHom K P (AlgebraicClosure P)
  let r : (P →ₐ[K] (AlgebraicClosure P)) → (F →ₐ[ℚ] (AlgebraicClosure P)) := fun σ => (σ.toRingHom.comp ι).toRatAlgHom
  have inj : Function.Injective r := by
    intro σ τ eq
    apply AlgHom.ext
    intro y
    exact dense.induction_on y (σ.toLinearMap.eqLocus τ.toLinearMap).closed_of_finiteDimensional
      (fun t => DFunLike.congr_fun eq t)
  have injρ : Function.Injective ρ := ρ.injective
  apply injρ
  simp only [map_sum, map_mul, ρ.commutes, trace_eq_sum_embeddings (AlgebraicClosure P), Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single ρ]
  · have h := rows b (r ρ) (r ρ)
    rw [ite_eq_left rfl] at h
    calc
      _ = ρ x * (∑ i, r ρ (b.traceDual i) * r ρ (b i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = ρ x := by rw [h,mul_one]
  · intro σ _ hσ
    have h := rows b (r ρ) (r σ)
    rw [ite_eq_right (inj.ne (Ne.symm hσ))] at h
    calc
      _ = σ x * (∑ i, r ρ (b.traceDual i) * r σ (b i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = 0 := by rw [h,mul_zero]
  · simp

end
end ACSP.Hermitian.TraceProjection
