import ACSP.HurwitzSymplecticReduction

/-! # The residue of a Hurwitz quaternion at two

In a characteristic two field with a primitive cube root z,
reduce i and j to 1 and σ to z.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

def residueValue (x : Tuple) : K :=
  (x.1 : K) + x.2.1 + x.2.2.1 + x.2.2.2*z

omit [CharP K 2] in
theorem residue_add (x y : Tuple) :
    residueValue z (x.add y) = residueValue z x + residueValue z y := by
  simp [residueValue,Tuple.add]
  ring

include root in
theorem residue_prod (x y : Tuple) :
    residueValue z (x.prod y) = residueValue z x * residueValue z y := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨e,f,g,l⟩ := y
  simp only [residueValue,Tuple.prod,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination -(d:K)*l * root +
    (-(b:K)*f-c*g-2*b*g+c*f-b*l-d*g+c*l+d*f+
      z*(b*g-c*f-c*l-d*f+d*l)) * (CharTwo.two_eq_zero (R := K))

def residueOrder : order →+* K where
  toFun x := residueValue z (digits x.val)
  map_one' := by
    change residueValue z (digits 1) = 1
    rw [show digits 1 = (1,0,0,0) by decide +kernel]
    simp [residueValue]
  map_zero' := by
    change residueValue z (digits 0) = 0
    rw [show digits 0 = (0,0,0,0) by decide +kernel]
    simp [residueValue]
  map_add' x y := by
    change residueValue z (digits (x.val+y.val)) = _
    rw [digits_add x.property y.property,residue_add]
  map_mul' x y := by
    change residueValue z (digits (x.val*y.val)) = _
    rw [digits_mul x.property y.property,residue_prod z root]

end
end ACSP.Hurwitz.Arithmetic
