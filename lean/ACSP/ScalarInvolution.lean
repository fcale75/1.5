import ACSP.AlbertInvolution

/-!
# The scalar -I in the quaternionic subgroup

In odd dimension -I has determinant -1. It fixes the quaternionic
matrices, but it acts by minus one on the complementary column.
Consequently ordinary scalar conjugation cannot describe this
embedding on every scalar isometry.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

def minusId (h : Mat D) : isometries h :=
  ⟨-1,by change (-(1 : Mat D))ᴴ * h * -(1 : Mat D) = h; simp⟩

theorem minusId_act (h : Mat D) (z : Mat D × Col D) :
    act (minusId h).val z = (z.1,-z.2) := by
  simp [act,conjugate,minusId,neg_mulVec]

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

namespace Coordinates
variable (C : Coordinates F D O)

theorem minusId_ne_one (S : ScalarStar F O) (d : Fˣ) :
    C.subgroup B d S (minusId _) ≠ 1 := by
  intro e
  have h := C.faithful B d S (e.trans (map_one _).symm)
  have a : -(1 : D) = 1 := congrArg (fun g => g.val.val 0 0) h
  have b := congrArg B.equiv a
  rw [map_neg,map_one] at b
  have r : -(1 : F) = 1 := congrArg QuaternionAlgebra.re b
  norm_num at r

theorem on_quaternionic {S : ScalarStar F O} (d : Fˣ)
    (g : isometries (gram (D := D) (d:F))) (A : Mat D)
    (ha : SelfAdjoint (weights d) (C.join A 0)) :
    ((C.subgroup B d S g).val ⟨C.join A 0,ha⟩).val = C.join (conjugate g.val A) 0 := by
  change C.encode d (act g.val (C.decode d (C.join A 0))) = _
  rw [← C.encode_zero (d := d),C.decode_encode,act,mulVec_zero,C.encode_zero]

end Coordinates
end
end ACSP.Cayley.Double
