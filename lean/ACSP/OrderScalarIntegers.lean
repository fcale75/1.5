import ACSP.DihedralMaximalOrder
import ACSP.QuaternionConjugation

/-! # Scalars and conjugation in a quaternion order -/
namespace ACSP.Hermitian.Orders
open Module
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
set_option maxHeartbeats 2000000

include B ord in
theorem fixed_integer {x : S} (h : star x = x) : ∃ n : ℤ, x = (n : S) := by
  obtain ⟨q,hq⟩ := B.fixed (show star (x : D) = (x : D) from congrArg Subtype.val h)
  have nz : S.toSubalgebra.toSubmodule ≠ ⊥ := by
    intro eq
    have mem : (1 : D) ∈ S.toSubalgebra.toSubmodule := S.one_mem
    rw [eq,Submodule.mem_bot] at mem
    exact one_ne_zero mem
  have hi := isIntegral_of_smul_mem_submodule S.toSubalgebra.toSubmodule nz ord.1 q
    (fun y hy => by rw [Algebra.smul_def,hq]; exact S.mul_mem x.property hy)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨n,Subtype.ext ?_⟩
  rw [← hq,← hn,algebraMap_int_eq,Int.coe_castRingHom,map_intCast]
  exact (map_intCast S.subtype n).symm

include B ord in
theorem pure_conjugator {x : S} (pure : star x = -x) (nz : x ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ c*x = -(x*c) := by
  have dim : finrank ℚ D = 4 := by
    rw [← B.vector.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hp : star (x : D) = -(x : D) := congrArg Subtype.val pure
  have ne : (x : D) ≠ 0 := fun e => nz (Subtype.ext e)
  obtain ⟨y,_,hy⟩ := B.scalarFixed.moving dim hp ne
  let z := (x : D)*y-y*x
  obtain ⟨a,_,ea⟩ := B.scalarFixed.square hp ne
  have anti : z*x = -((x : D)*z) := by
    unfold z
    rw [sub_mul,mul_sub,← mul_assoc (x : D) x,mul_assoc y,ea,Algebra.commutes,
      mul_assoc,neg_sub]
  obtain ⟨m,nm,mem⟩ := ord.2 z
  refine ⟨⟨m • z,mem⟩,?_,Subtype.ext ?_⟩
  · intro eq
    have hz : m • z = (0 : D) := congrArg Subtype.val eq
    have : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
    rw [zsmul_eq_mul] at hz
    exact mul_ne_zero (Int.cast_ne_zero.mpr nm) (sub_ne_zero.mpr hy) hz
  · change (m • z)*(x : D) = -((x : D)*(m • z))
    rw [smul_mul_assoc,mul_smul_comm,anti,smul_neg]

end
end ACSP.Hermitian.Orders
