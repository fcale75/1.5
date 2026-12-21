import ACSP.ClassBasis
import ACSP.HeckeCoefficients

/-!
# Comparing a Hecke operator to one at a different prime

Apply the diagonal operators of Frobenius traces to a single lift of
the given vector. Every resulting class value is a continuous function
of the Galois element, including the denominators of the change of
basis. Near the given Frobenius all these values differ by multiples
of two. Chebotarev furnishes another prime in this neighborhood.
-/
namespace ACSP.Hecke
open Matrix Module Filter Topology OddDivision ClassSet
noncomputable section
variable {K k G I C Q : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] [Group G] [TopologicalSpace G]
    [Finite I] [Finite C]

theorem nearby_traces (σ : order K →+* k) (frob : Q → G)
    (ρ : I → G →* (Matrix (Fin 2) (Fin 2) (order K))ˣ)
    (ct : ∀ i a b, Continuous (fun g => (ρ i g).val a b))
    (B : Basis I K (C → K)) (T : Q → (C → K) →ₗ[K] C → K)
    (eig : ∀ i q, T q (B i) = (ρ i (frob q)).val.trace.val • B i)
    (w : C → K) (y : Q → C → order K)
    (eq : ∀ q, coefficients (algebraMap (order K) K) (y q) = T q w)
    (q : Q) (dense : Dense {g | ∃ r, r ≠ q ∧ IsConj g (frob r)}) :
    ∃ r, r ≠ q ∧ ∀ c, σ (y r c) = σ (y q c) := by
  classical
  let _ := Fintype.ofFinite I
  let F := fun g c => ∑ i, (B.repr w i) * ((ρ i g).val.trace.val * B i c)
  have cont (c : C) : Continuous (fun g => F g c) := by
    apply continuous_finsetSum
    intro i _
    have tr : Continuous (fun g => (ρ i g).val.trace) := by
      simp_rw [trace_fin_two]
      exact (ct i 0 0).add (ct i 1 1)
    exact continuous_const.mul ((continuous_subtype_val.comp tr).mul continuous_const)
  have value (r : Q) (c : C) : F (frob r) c = (y r c).val := by
    change _ = coefficients (algebraMap (order K) K) (y r) c
    rw [eq,← B.sum_repr w,map_sum]
    simp only [map_smul,eig,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  let d := (2 : order K)
  have nd : d ≠ 0 := two_ne_zero
  have pos : 0 < ‖d.val‖ := norm_pos_iff.mpr (mt (order K).coe_eq_zero_iff.mp nd)
  have near : ∀ᶠ g in 𝓝 (frob q), ∀ c, ‖F g c - F (frob q) c‖ < ‖d.val‖ := by
    rw [eventually_all]
    intro c
    exact (((cont c).sub continuous_const).norm.tendsto (frob q)).eventually
      (gt_mem_nhds (by simpa [F] using pos))
  obtain ⟨g,⟨r,nr,h⟩,hg⟩ := dense.inter_nhds_nonempty near
  have same (i : I) : (ρ i g).val.trace = (ρ i (frob r)).val.trace := by
    obtain ⟨u,e⟩ := isConj_iff.mp ((ρ i).map_isConj h)
    rw [← e,Units.val_mul,trace_mul_comm,Units.val_mul,← Matrix.mul_assoc,
      ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]
  refine ⟨r,nr,fun c => ?_⟩
  have e : F g c = F (frob r) c := by simp only [F,same]
  have small : ‖F g c - F (frob q) c‖ < ‖d.val‖ := hg c
  rw [e,value,value] at small
  obtain ⟨a,ha⟩ := (divisible nd (x := y r c - y q c)).mpr small.le
  apply sub_eq_zero.mp
  rw [← map_sub,ha,map_mul,show σ d = 0 by unfold d; rw [map_ofNat,CharTwo.two_eq_zero],zero_mul]

end
end ACSP.Hecke
