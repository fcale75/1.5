import ACSP.QuaternionScalarProjection
import ACSP.QuaternionPlaces

/-! # Two pure generators without a choice of quaternion coordinates

If a nonzero pure element i commuted with every pure element y, then
iy would be scalar, and 1 and i⁻¹ would span the entire algebra. -/
namespace ACSP.Hermitian
open Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
local notation "ι" => algebraMap F D

def ScalarFixed (F D : Type) [Field F] [DivisionRing D] [StarRing D] [Algebra F D] : Prop :=
  ∀ x : D, star x = x ↔ ∃ c : F, algebraMap F D c = x

namespace ScalarFixed
variable (fix : ScalarFixed F D) (dim : finrank F D = 4)

include fix dim in
omit [CharZero F] in
theorem pure : ∃ i : D, star i = -i ∧ i ≠ 0 := by
  have h : ¬ Function.Surjective (Algebra.linearMap F D) := by
    intro surj
    have z := LinearMap.finrank_le_finrank_of_surjective surj
    rw [dim,finrank_self] at z
    omega
  unfold Function.Surjective at h
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨star x - x,by rw [star_sub,star_star,neg_sub],
    fun bad => hx ((fix x).mp (sub_eq_zero.mp bad))⟩

include fix dim in
theorem moving {i : D} (hi : star i = -i) (nz : i ≠ 0) :
    ∃ y : D, star y = -y ∧ i*y ≠ y*i := by
  by_contra! h
  let f : F × F →ₗ[F] D := (LinearMap.fst F F F).smulRight (1:D) +
    (LinearMap.snd F F F).smulRight i⁻¹
  have surj : Function.Surjective f := by
    intro x
    let y := x - star x
    have hy : star y = -y := by unfold y; rw [star_sub,star_star,neg_sub]
    obtain ⟨r,hr⟩ := (fix (x + star x)).mp (by rw [star_add,star_star,add_comm])
    obtain ⟨s,hs⟩ := (fix (i*y)).mp (by rw [star_mul,hy,hi,neg_mul_neg,h y hy])
    have eq : f (r,s) = (2:F) • x := by
      change r • (1:D) + s • i⁻¹ = _
      rw [Algebra.smul_def,Algebra.smul_def,hr,mul_one,Algebra.commutes,hs,
        inv_mul_cancel_left₀ nz,two_smul]
      unfold y
      abel
    exact ⟨(2:F)⁻¹ • (r,s),by rw [map_smul,eq,inv_smul_smul₀ (by norm_num : (2:F) ≠ 0)]⟩
  have z := LinearMap.finrank_le_finrank_of_surjective surj
  rw [dim,Module.finrank_prod,finrank_self] at z
  omega

include fix in
omit [CharZero F] in
theorem square {i : D} (hi : star i = -i) (nz : i ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ i*i = ι a := by
  obtain ⟨a,e⟩ := (fix (i*i)).mp (by rw [star_mul,hi,neg_mul_neg])
  refine ⟨a,?_,e.symm⟩
  rintro rfl
  exact mul_ne_zero nz nz (e.symm.trans (map_zero _))

include fix dim in
theorem presentation : ∃ a b : F, Nonempty (D ≃ₐ[F] ℍ[F,a,b]) := by
  obtain ⟨i,hi,ni⟩ := fix.pure dim
  obtain ⟨y,hy,ne⟩ := fix.moving dim hi ni
  let j := i*y-y*i
  have hj : star j = -j := by
    unfold j
    rw [star_sub,star_mul,star_mul,hi,hy,neg_mul_neg,neg_mul_neg,neg_sub]
  obtain ⟨a,na,ea⟩ := fix.square hi ni
  obtain ⟨b,nb,eb⟩ := fix.square hj (sub_ne_zero.mpr ne)
  have anti : j*i = -(i*j) := by
    unfold j
    rw [sub_mul,mul_sub,← mul_assoc i i,mul_assoc y,ea,Algebra.commutes,mul_assoc,neg_sub]
  obtain ⟨e⟩ := LocalQuaternion.presentation na nb dim ea eb anti
  exact ⟨a,b,⟨e.symm⟩⟩

end ScalarFixed
end
end ACSP.Hermitian
