import ACSP.MaximalFrame
import ACSP.QuaternionHecke
import ACSP.IntegralGL

/-! # Maximality of the integral group in GL₂

The trace of every element of a compact subgroup is integral. Multiplying
by an integral shear and taking trace differences recovers one entry.
A permutation of the rows and columns recovers the others. -/
namespace ACSP.ClassSet
open Matrix Hecke
noncomputable section
variable {K : Type} [NormedField K] (O : Subring K)
    (unit : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* GL (Fin 2) K) (ct : Continuous ρ)

def upperOne (K : Type) [Field K] : GL (Fin 2) K :=
  ⟨!![1,1;0,1],!![1,-1;0,1],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

theorem integral_upperOne : integralGL O (upperOne K) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact O.zero_mem | exact O.one_mem | exact O.neg_mem O.one_mem

include unit ct in
theorem compact_trace (g : G) : (ρ g).val.trace ∈ O := by
  obtain ⟨b,hb⟩ := bounded_conjugate ρ fun i j =>
    (Units.continuous_val.comp ct).matrix_elem i j
  have h : (b⁻¹ * ρ g * b).val.trace ∈ O := by
    rw [trace_fin_two]
    exact O.add_mem ((unit _).mpr (hb _ _ _)) ((unit _).mpr (hb _ _ _))
  rwa [Units.val_mul,trace_mul_comm,Units.val_mul,← Matrix.mul_assoc,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mul] at h

include unit ct in
theorem maximal_integral (large : ∀ x, integralGL O x → x ∈ ρ.range)
    (g : G) : integralGL O (ρ g) := by
  obtain ⟨u,hu⟩ := large _ (integral_upperOne O)
  obtain ⟨s,hs⟩ := large _ (integral_interchange O)
  have entry (x : G) : (ρ x).val 1 0 ∈ O := by
    have m := O.sub_mem (compact_trace O unit ρ ct (x*u)) (compact_trace O unit ρ ct x)
    rw [map_mul,hu,Units.val_mul] at m
    have e : ((ρ x).val * (upperOne K).val).trace - (ρ x).val.trace = (ρ x).val 1 0 := by
      simp [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,upperOne]
    rwa [e] at m
  have all (x : G) (i j : Fin 2) : (ρ x).val i j ∈ O := by
    fin_cases i <;> fin_cases j
    · simpa [map_mul,hs,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,interchange] using entry (s*x)
    · simpa [map_mul,hs,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,interchange, Matrix.vecMul, dotProduct] using entry (s*x*s)
    · exact entry x
    · simpa [map_mul,hs,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,interchange] using entry (x*s)
  exact ⟨all g,by rw [Units.inv_eq_val_inv,← map_inv]; exact all g⁻¹⟩

end
end ACSP.ClassSet
