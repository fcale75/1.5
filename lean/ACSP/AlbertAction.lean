import ACSP.ColumnGroup

/-!
# The quaternionic subgroup of automorphisms of the Albert algebra

The action on the column is faithful. In particular minus the identity
fixes the quaternionic matrices and negates the complementary summand.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
    [CharZero F] {S : ScalarStar F O}

namespace Coordinates
variable (C : Coordinates F D O)
local notation "H" => gram (D := D) (d : F)
local notation "J" => space (weights d) S

omit [CharZero F] in
theorem decode_form (p : J) :
    (C.decode d p.val).1ᴴ * H = H * (C.decode d p.val).1 :=
  hermitian_iff.mp ((C.split_iff).mp p.property).1

def move (g : isometries H) (p : J) : J :=
  ⟨C.encode d (act g.val (C.decode d p.val)),
    C.encode_iff.mpr (act_hermitian g.property (C.decode_form p))⟩

omit [CharZero F] in
theorem move_apply (g : isometries H) {z : Mat D × Col D} (h : z.1ᴴ * H = H * z.1) :
    (C.move g (⟨C.encode d z,C.encode_iff.mpr h⟩ : J)).val = C.encode d (act g.val z) := by
  change C.encode d (act g.val (C.decode d (C.encode d z))) = _
  rw [C.decode_encode]

theorem move_one (p : J) : C.move (D := D) 1 p = p := by
  apply Subtype.ext
  change C.encode d (act 1 (C.decode d p.val)) = p.val
  rw [act_one,C.encode_decode p.property]

omit [CharZero F] in
theorem move_mul (g k : isometries H) (p : J) : C.move (g*k) p = C.move g (C.move k p) := by
  apply Subtype.ext
  change C.encode d (act (g.val*k.val) (C.decode d p.val)) =
    C.encode d (act g.val (C.decode d (C.encode d (act k.val (C.decode d p.val)))))
  rw [C.decode_encode,act_mul]

theorem move_add (g : isometries H) (p q : J) : C.move g (p+q) = C.move g p + C.move g q := by
  have e : C.decode d (p.val + q.val) = C.decode d p.val + C.decode d q.val := by
    apply (Function.LeftInverse.injective (C.decode_encode d))
    rw [C.encode_add,C.encode_decode p.property,C.encode_decode q.property,
      C.encode_decode (show SelfAdjoint (weights d) (p.val+q.val) from (p+q).property)]
  apply Subtype.ext
  change C.encode d (act g.val (C.decode d (p.val+q.val))) = _ + _
  rw [e,act_add,C.encode_add]
  rfl

include B in
theorem move_smul (g : isometries H) (a : F) (p : J) : C.move g (a • p) = a • C.move g p := by
  have e : C.decode d (a • p.val) = a • C.decode d p.val := by
    apply (Function.LeftInverse.injective (C.decode_encode d))
    rw [C.encode_smul B,C.encode_decode p.property,
      C.encode_decode (show SelfAdjoint (weights d) (a • p.val) from (a • p).property)]
  apply Subtype.ext
  change C.encode d (act g.val (C.decode d (a • p.val))) = a • (C.move g p).val
  rw [e,act_smul,C.encode_smul B]
  rfl

def moveEquiv (g : isometries H) : J ≃ₗ[F] J where
  toFun := C.move g
  invFun := C.move g⁻¹
  left_inv p := by rw [← C.move_mul,inv_mul_cancel,C.move_one]
  right_inv p := by rw [← C.move_mul,mul_inv_cancel,C.move_one]
  map_add' := C.move_add g
  map_smul' := C.move_smul B g

variable [IsScalarTower F O O] [SMulCommClass F O O]

include B in
theorem move_sq (g : isometries H) (p : J) : C.move g (sq p) = sq (C.move g p) := by
  let z := C.decode d p.val
  have h := C.decode_form p
  have e : (sq p).val = C.encode d (square B H (C.c*(d:F)) z) := by
    rw [← C.encode_square B d.ne_zero h,C.encode_decode p.property]
    rfl
  apply Subtype.ext
  change C.encode d (act g.val (C.decode d (sq p).val)) =
    C.encode d (act g.val z) * C.encode d (act g.val z)
  rw [e,C.decode_encode,C.move_square B d.ne_zero h g.property]

def subgroup (d : Fˣ) (S : ScalarStar F O) :
    isometries (gram (D := D) (d : F)) →* automorphisms (weights d) S where
  toFun g := ⟨C.moveEquiv B g,C.move_sq B g⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact C.move_one
  map_mul' g k := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact C.move_mul g k

theorem faithful (d : Fˣ) (S : ScalarStar F O) : Function.Injective (C.subgroup B d S) := by
  intro g k e
  have eq (u : Col D) : g.val.val *ᵥ u = k.val.val *ᵥ u := by
    have h : (0 : Mat D)ᴴ * gram (D := D) (d : F) = gram (D := D) (d : F) * 0 := by simp
    let p : space (weights d) S := ⟨C.encode d (0,u),C.encode_iff.mpr h⟩
    have f : C.move g p = C.move k p :=
      congrArg (fun a : automorphisms (weights d) S => a.val p) e
    have r := congrArg Subtype.val f
    unfold p at r
    rw [C.move_apply g (z := (0,u)) h,C.move_apply k (z := (0,u)) h] at r
    exact congrArg Prod.snd ((Function.LeftInverse.injective (C.decode_encode d)) r)
  apply Subtype.ext
  apply Units.ext
  ext i j
  simpa using congrFun (eq (Pi.single j 1)) i

end Coordinates
end
end ACSP.Cayley.Double
