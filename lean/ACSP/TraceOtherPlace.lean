import ACSP.TraceProjection

/-! # A local trace reconstructs zero at every other place over the same prime -/
namespace ACSP.Hermitian.TraceProjection
open Module
noncomputable section
open scoped Classical
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]
variable {K P R : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NontriviallyNormedField P] [Algebra K P] [ContinuousSMul K P]
    [FiniteDimensional K P] [NontriviallyNormedField R] [CharZero R]
    [Algebra K R] [ContinuousSMul K R] [FiniteDimensional K R]


theorem other (b : Basis I ℚ F) (ι : F →+* P) (κ : F →+* R)
    (dense : DenseRange (fun a => (ι a,κ a))) (x : P) :
    ∑ i, κ (b i) * algebraMap K R (Algebra.trace K P (x * ι (b.traceDual i))) = 0 := by
  let ρ : R →ₐ[K] (AlgebraicClosure R) := Algebra.algHom K R (AlgebraicClosure R)
  let r := (ρ.toRingHom.comp κ).toRatAlgHom
  have ne (σ : P →ₐ[K] AlgebraicClosure R) : r ≠ (σ.toRingHom.comp ι).toRatAlgHom := by
    intro eq
    let u := σ.toLinearMap.comp (LinearMap.fst K P R)
    let v := ρ.toLinearMap.comp (LinearMap.snd K P R)
    have e : (1,0) ∈ u.eqLocus v := dense.induction_on (1,0)
      (u.eqLocus v).closed_of_finiteDimensional (fun a => (DFunLike.congr_fun eq a).symm)
    change σ 1 = ρ 0 at e
    rw [map_one,map_zero] at e
    exact one_ne_zero e
  have inj : Function.Injective ρ := ρ.injective
  apply inj
  simp only [map_sum,map_mul,ρ.commutes,trace_eq_sum_embeddings (AlgebraicClosure R),
    Finset.mul_sum,map_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  have h := rows b.traceDual r (σ.toRingHom.comp ι).toRatAlgHom
  rw [Basis.traceDual_traceDual,ite_eq_right (ne σ)] at h
  calc
    _ = σ x * (∑ i, r (b i) * σ (ι (b.traceDual i))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    _ = 0 := by rw [show ∑ i, r (b i) * σ (ι (b.traceDual i)) = 0 from h,mul_zero]

end
end ACSP.Hermitian.TraceProjection
