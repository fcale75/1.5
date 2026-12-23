import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Matrix.Basic
import ACSP.CurveEndRank

/-! # Clearing denominators for a right-regular element of a finite rank ring

Only finite rank of the additive group is needed. We do not assume
finite generation or choose a basis for the endomorphism ring.
-/
namespace ACSP.Polarization.Snapper
open Cardinal Module
noncomputable section
set_option maxHeartbeats 1600000

theorem finite_rank_coordinates {I V W : Type} [AddCommGroup V] [AddCommGroup W]
    (h : Module.rank ℤ W < ℵ₀) (s : Finset I)
    (u : I → V →ₗ[ℤ] W) (sep : ∀ v, (∀ i ∈ s, u i v = 0) → v = 0) :
    Module.rank ℤ V < ℵ₀ := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty =>
    rw [show Module.rank ℤ V = 0 from rank_eq_zero_iff.mpr fun v =>
      ⟨1,one_ne_zero,by rw [sep v (by simp),smul_zero]⟩]
    exact aleph0_pos
  | @insert i s _ ih =>
    rw [← (u i).rank_range_add_rank_ker]
    apply add_lt_aleph0 ((Submodule.rank_le _).trans_lt h)
    apply ih (fun j => (u j).comp (LinearMap.ker (u i)).subtype)
    intro v hv
    apply Subtype.ext
    apply sep
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact v.property
    exact hv j hj'

theorem matrix_finite_rank {J R : Type} [Fintype J] [Ring R] (h : Module.rank ℤ R ≤ 4) :
    Module.rank ℤ (Matrix J J R) < ℵ₀ := by
  let u (p : J × J) : Matrix J J R →ₗ[ℤ] R :=
    (AddMonoidHom.mk' (fun m : Matrix J J R => m p.1 p.2) (fun _ _ => rfl)).toIntLinearMap
  refine finite_rank_coordinates (h.trans_lt (by norm_num)) Finset.univ u ?_
  intro v hv
  exact Matrix.ext fun i j => hv (i,j) (Finset.mem_univ _)

theorem complement_in_ring {R : Type} [Ring R] (h : Module.rank ℤ R < ℵ₀)
    (a : R) (inj : Function.Injective (fun b : R => b * a)) :
    ∃ (b : R) (n : ℕ), 0 < n ∧ b * a = n • (1:R) ∧ a * b = n • (1:R) := by
  let f : R →ₗ[ℤ] R := (AddMonoidHom.mk' (fun b => b * a) (fun _ _ => add_mul ..)).toIntLinearMap
  have full : Module.rank ℤ (LinearMap.range f) = Module.rank ℤ R :=
    (LinearEquiv.ofInjective f inj).rank_eq.symm
  have z : Module.rank ℤ (R ⧸ LinearMap.range f) = 0 := by
    have eq := (LinearMap.range f).rank_quotient_add_rank
    rw [full] at eq
    have t := congrArg Cardinal.toNat eq
    have lt := (Cardinal.add_lt_aleph0_iff.mp (eq.trans_lt h)).1
    rw [Cardinal.toNat_add lt h] at t
    exact (Cardinal.toNat_eq_zero.mp (Nat.add_left_cancel (by
      rw [add_comm,t,add_zero]))).resolve_right (not_le.mpr lt)
  obtain ⟨m,nz,eq⟩ := rank_eq_zero_iff.mp z ((LinearMap.range f).mkQ (1:R))
  rw [← map_zsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at eq
  obtain ⟨b,hb⟩ := eq
  change b * a = m • (1:R) at hb
  have ab : a * b = m • (1:R) := by
    apply inj
    change a * b * a = (m • (1:R)) * a
    rw [mul_assoc,hb,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
  have pos := Int.natAbs_pos.mpr nz
  rcases Int.natAbs_eq m with hp|hn
  · exact ⟨b,m.natAbs,pos,by rw [hb,hp,natCast_zsmul,Int.natAbs_natCast],
      by rw [ab,hp,natCast_zsmul,Int.natAbs_natCast]⟩
  exact ⟨-b,m.natAbs,pos,by rw [neg_mul,hb,hn,neg_smul,neg_neg,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast],
    by rw [mul_neg,ab,hn,neg_smul,neg_neg,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]⟩

end
end ACSP.Polarization.Snapper
