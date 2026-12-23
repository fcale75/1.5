import ACSP.HurwitzInflationPrimes

/-! # Counting ordered pairs with symplectic product one

For each nonzero first vector the second vector lies in an
affine hyperplane. Translation identifies all the fibers.
-/
namespace ACSP.Hurwitz.SymplecticCount
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (B : LinearMap.BilinForm F V)

abbrev Pair := {e : V × V // B e.1 e.2 = 1}

def byFirst : Pair B ≃ Σ x : {x : V // x ≠ 0}, {y : V // B x.val y = 1} where
  toFun e := ⟨⟨e.val.1,by
    intro h
    have z := e.property
    rw [h,map_zero,LinearMap.zero_apply] at z
    exact zero_ne_one z⟩,e.val.2,e.property⟩
  invFun u := ⟨(u.1.val,u.2.val),u.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splitFiber (x v : V) (hv : B x v = 1) :
    V ≃ F × {y : V // B x y = 1} where
  toFun y := (B x y,⟨y + (1 - B x y) • v,by
    rw [map_add,map_smul,hv,smul_eq_mul,mul_one]
    abel⟩)
  invFun u := u.2.val - (1 - u.1) • v
  left_inv _ := add_sub_cancel_right _ _
  right_inv := by
    rintro ⟨c,y,hy⟩
    have e : B x (y - (1-c) • v) = c := by
      rw [map_sub,map_smul,hv,hy,smul_eq_mul,mul_one]
      abel
    exact Prod.ext e (Subtype.ext (by
      change y - (1-c) • v + (1-B x (y - (1-c) • v)) • v = y
      rw [e,sub_add_cancel]))

end
end ACSP.Hurwitz.SymplecticCount
