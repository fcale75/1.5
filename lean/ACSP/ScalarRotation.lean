import ACSP.ColumnVolume

/-! # Ordinary conjugation on the entire Albert algebra for scalar rotations -/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]

/-- Matrix multiplication a p b, with scalar matrices on the two sides. -/
def scalarProduct (a b : Mat F) (p : Mat O) : Mat O :=
  Matrix.of fun i j => ∑ k, b k j • ∑ l, a i l • p l k

namespace Coordinates
variable (C : Coordinates F D O)

local notation "ι" => over (F := F) D
local notation "H" => gram (D := D) (d : F)

theorem scalar_join (a b : Mat F) (A W : Mat D) :
    scalarProduct a b (C.join A W) = C.join (ι a * A * ι b) (ι a * W * ι b) := by
  ext i j
  apply C.pair.injective
  rw [C.join_pair,scalarProduct,Matrix.of_apply]
  apply Prod.ext <;>
    simp only [map_sum,map_smul,C.join_pair,Prod.fst_sum,Prod.snd_sum,
      Prod.smul_fst,Prod.smul_snd,Matrix.mul_apply,right_entry,left_entry]

include B in
theorem scalar_encode {a b : Mat F} (det : a.det = 1) {g : isometries H}
    (val : g.val.val = ι a) (inv : g.val.inv = ι b) (z : Mat D × Col D) :
    C.encode d (act g.val z) = scalarProduct a b (C.encode d z) := by
  rw [encode,encode,C.scalar_join]
  change C.join (conjugate g.val z.1) (skew (d:F) (g.val.val *ᵥ z.2)) = _
  rw [← skew_conjugate B d.ne_zero det val g.property]
  simp only [conjugate,val,inv]

variable [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

theorem scalar_action {S : ScalarStar F O} {a b : Mat F} (det : a.det = 1)
    {g : isometries H} (val : g.val.val = ι a) (inv : g.val.inv = ι b)
    (p : space (weights d) S) :
    ((C.subgroup B d S g).val p).val = scalarProduct a b p.val := by
  change C.encode d (act g.val (C.decode d p.val)) = _
  rw [C.scalar_encode B det val inv,C.encode_decode p.property]

end Coordinates
end
end ACSP.Cayley.Double
