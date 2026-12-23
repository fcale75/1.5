import ACSP.DihedralBundleMatrix

/-! # The twist by the negative of the divisor z = 0

Apply the cube to x,z,-z. The change of variables (x,z) ↦ (x,x-z)
is its own inverse, so the two indicated factors are independent.
-/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion
noncomputable section
variable {D O C I : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D}
variable {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m

namespace EllipticRows
variable {B : PicardAction ι (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
local notation "x₀" => (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "y₀" => (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin m)
local notation "z₀" => (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin m)


def rowMatrix (w : (J) → O) : Matrix (J) (J) O :=
  of fun i j => if i = x₀ then w j else 0

omit [StarRing O] in
theorem row_add (w u : (J) → O) : rowMatrix (w+u) = rowMatrix w + rowMatrix u := by
  ext i j
  by_cases h : i = x₀ <;> simp [rowMatrix,h]

theorem twist
    (rows : ∀ w, B.pull (rowMatrix w) (R.origin (Pi.single x₀ 1)) = R.origin w) :
    R.bundle - R.origin (Pi.single z₀ 1) =
      R.origin (Pi.single x₀ 1) - R.origin (Pi.single x₀ 1 - Pi.single z₀ 1) +
        R.origin (Pi.single y₀ 1) + ∑ i : Fin m, R.translate (Pi.single (Sum.inr i) 1) := by
  let x : (J) → O := Pi.single x₀ 1
  let z : (J) → O := Pi.single z₀ 1
  let L := R.origin x
  let X := rowMatrix x
  let Z := rowMatrix z
  have h := (B.cube L).cube (.ofAdd X) (.ofAdd Z) (.ofAdd (-Z))
  change B.pull (X + Z + -Z) L = B.pull (X+Z) L + B.pull (X + -Z) L +
    B.pull (Z + -Z) L - B.pull X L - B.pull Z L - B.pull (-Z) L at h
  have q : B.pull 0 L = 0 := (B.cube L).one
  have e : B.inv L = L := R.even_origin x
  have t : X + -Z = rowMatrix (x-z) := by
    apply add_right_cancel (b := Z)
    rw [add_assoc,neg_add_cancel,add_zero]
    change rowMatrix x = rowMatrix (x-z) + rowMatrix z
    rw [← row_add,sub_add_cancel]
  rw [add_neg_cancel_right,add_neg_cancel,q,B.minus,e,t] at h
  unfold X Z L x z at h
  rw [← row_add,rows,rows,rows,rows] at h
  rw [bundle,poincare]
  nth_rw 1 [h]
  abel

def changeXZ (T : Type) [AddCommGroup T] : (T × T) ≃+ (T × T) where
  toFun p := (p.1,p.1-p.2)
  invFun p := (p.1,p.1-p.2)
  left_inv p := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv p := Prod.ext rfl (sub_sub_cancel _ _)
  map_add' p q := Prod.ext rfl (by simp only [Prod.fst_add,Prod.snd_add]; abel)

end EllipticRows
end
end ACSP.Hermitian.Form.UnitPair.Frame
