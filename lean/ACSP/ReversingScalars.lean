import ACSP.RationalNorm
import ACSP.LocalSteps
import ACSP.PureFactor

/-!
# Two pure quaternions reversing the same rotation

Choose p perpendicular to the pure part of u. If u is nonreal,
p and q = p (u - star u) are orthogonal pure quaternions, both
intertwining u with its inverse.
-/
namespace ACSP.Hermitian.Reversal
open QuaternionModel
noncomputable section
variable {D F : Type} [DivisionRing D] [StarRing D] [Field F] [Algebra F D]
    (B : QuaternionModel F D) {u p q : D}

structure Perpendicular (u p q : D) : Prop where
  np : p ≠ 0
  nq : q ≠ 0
  sp : star p = -p
  sq : star q = -q
  orth : p*q = -(q*p)
  pu : p*u = star u*p
  qu : q*u = star u*q

include B in
theorem perpendicular [CharZero F] (ne : u ≠ star u) : ∃ p q, Perpendicular u p q := by
  obtain ⟨p,np,sp,s⟩ := Isotropic.pureFactor B u
  rw [star_mul,sp,mul_neg,neg_inj] at s
  have su : p * star u = u * p := by
    have tr : star (u + star u) = u + star u := by simp [add_comm]
    obtain ⟨a,h⟩ := B.fixed tr
    have cm := Algebra.commutes (R := F) a p
    rw [h,add_mul,mul_add,s] at cm
    exact add_left_cancel (by simpa [add_comm,add_left_comm,add_assoc] using cm.symm :
      p*u + p*star u = p*u + u*p)
  let z := u - star u
  have oz : z*p = -(p*z) := by unfold z; rw [sub_mul,mul_sub,s,su,neg_sub]
  have sz : star z = -z := by simp [z]
  refine ⟨p,p*z,np,mul_ne_zero np (sub_ne_zero.mpr ne),sp,?_,?_,s.symm,?_⟩
  · rw [star_mul,sz,sp,neg_mul_neg,oz]
  · rw [mul_assoc p z p,oz,mul_neg,neg_neg]
  have cm : z*u = u*z := by unfold z; rw [sub_mul,mul_sub,(B.comm u).eq]
  rw [mul_assoc,cm,← mul_assoc,← s,mul_assoc]

def combination (p q : D) (x y : F) : D := x • p + y • q

variable (orth : Perpendicular u p q)

include orth in
theorem intertwine (x y : F) : combination p q x y * u = star u * combination p q x y := by
  rw [combination,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    orth.pu,orth.qu]

include B orth in
theorem pure (x y : F) : star (combination p q x y) = -combination p q x y := by
  simp only [combination,Algebra.smul_def,star_add,star_mul,B.star_scalar,orth.sp,orth.sq,
    mul_neg,← Algebra.commutes,neg_add]

include orth in
theorem cross (x y z w : F) :
    combination p q x y * combination p q z (-w) =
      combination p q z w * combination p q x (-y) := by
  simp only [combination,neg_smul,mul_add,add_mul,mul_neg,smul_mul_assoc,
    mul_smul_comm,smul_add,smul_smul,orth.orth,smul_neg,
    mul_comm z x,mul_comm z y,mul_comm w x,mul_comm w y]
  abel

include orth in
theorem combination_norm (x y : F) :
    combination p q x y * star (combination p q x y) =
      algebraMap F D (x^2 * B.nrd p + y^2 * B.nrd q) := by
  rw [pure B orth,map_add,map_mul,map_mul,B.nrd_scalar,B.nrd_scalar,orth.sp,orth.sq,
    ← Algebra.smul_def,← Algebra.smul_def]
  simp only [combination,add_mul,mul_add,mul_neg,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_smul,orth.orth,smul_neg,mul_comm y x,pow_two]
  abel

end
end ACSP.Hermitian.Reversal
