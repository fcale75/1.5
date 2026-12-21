import ACSP.CyclicArithmetic
import ACSP.StableLattice

/-! # Invariants and differences for an operator of finite period -/
namespace ACSP.ClassSet
open Module
noncomputable section

variable {K Y : Type*} [Field K] [CharZero K] [AddCommGroup Y] [Module K Y]

theorem cyclic_span {n : ℕ} (odd : Odd n) (U : End K Y) (period : ∀ y, (U^n) y = y)
    (V : Submodule K Y) (fix : ∀ y, U y = y → y ∈ V)
    (diff : V.comap (U - LinearMap.id) = ⊤) : V = ⊤ := by
  apply top_unique
  intro y _
  have step (x : Y) : U x - x ∈ V := by
    change x ∈ V.comap (U - LinearMap.id)
    rw [diff]
    exact Submodule.mem_top
  have powers (i : ℕ) : (U^i) y - y ∈ V := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,← sub_add_sub_cancel (U ((U^i) y)) ((U^i) y) y]
      exact V.add_mem (step _) ih
  have sum : ∑ i ∈ Finset.range n, (U^i) y ∈ V := by
    apply fix
    rw [map_sum,← sub_eq_zero,← Finset.sum_sub_distrib]
    simp only [← Module.End.mul_apply,← pow_succ']
    rw [Finset.sum_range_sub (fun i => (U^i) y),period,pow_zero,Module.End.one_apply,sub_self]
  have h := V.sub_mem sum (V.sum_mem (t := Finset.range n) (fun i _ => powers i))
  rw [Finset.sum_sub_distrib,sub_sub_cancel,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul K] at h
  have nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨m,rfl⟩ := odd; omega)
  simpa only [inv_smul_smul₀ nz] using V.smul_mem (n:K)⁻¹ h

end
end ACSP.ClassSet

namespace ACSP.Hecke.IntegralModel
open Matrix OddDivision
variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K]
    [IsUltrametricDist K] {ρ : G →* GL (Fin 2) K}

theorem scalar_back (M : IntegralModel ρ) (g : G) {c : order K}
    (sc : (M.τ g).val = c • (1 : Matrix (Fin 2) (Fin 2) (order K))) :
    (ρ g).val = c.val • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have h := (M.conj g).symm
  rw [sc,Units.val_mul,Units.val_mul] at h
  have e : (order K).subtype.mapMatrix (c • (1 : Matrix (Fin 2) (Fin 2) (order K))) =
      c.val • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    by_cases hij : i = j <;> simp [hij,RingHom.mapMatrix_apply]
  rw [e] at h
  have a := congrArg (fun z => M.b.val * z * (M.b⁻¹).val) h
  simp only [← mul_assoc,Units.mul_inv,one_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul] at a
  rwa [mul_assoc,Units.mul_inv,mul_one] at a

end ACSP.Hecke.IntegralModel
