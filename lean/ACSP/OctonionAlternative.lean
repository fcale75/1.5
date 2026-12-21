import ACSP.OctonionNorm

/-! # The two alternative laws from multiplication by the conjugate -/
namespace ACSP.Cayley.Octonion
open scoped Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "P" => ℍ[F] × ℍ[F]

open Quaternion

theorem cancel (x y : Octonion F) : star x * (x*y) = norm x • y := by
  let a := x.pair.1
  let b := x.pair.2
  let c := y.pair.1
  let d := y.pair.2
  change product (conj (a,b)) (product (a,b) (c,d)) = (normSq a + normSq b) • ((c,d) : P)
  apply Prod.ext
  · change star a * (a*c - star d*b) - star (d*a + b*star c) * (-b) = (normSq a + normSq b) • c
    rw [mul_sub,← mul_assoc (star a) a,star_mul_self,coe_mul_eq_smul,
      star_add,star_mul,star_mul,star_star,mul_neg,sub_neg_eq_add,add_mul,
      mul_assoc (star a),mul_assoc c,star_mul_self,mul_coe_eq_smul,add_smul]
    abel
  change (d*a + b*star c) * star a + (-b) * star (a*c - star d*b) = (normSq a + normSq b) • d
  rw [add_mul,mul_assoc d,self_mul_star,mul_coe_eq_smul,
    neg_mul,star_sub,star_mul,star_mul,star_star,mul_sub b,
    ← mul_assoc b (star b),self_mul_star,coe_mul_eq_smul,mul_assoc b,add_smul]
  abel

theorem left (x y : Octonion F) : x * (x*y) = (x*x)*y := by
  have h : star x = (2*x.pair.1.re) • (1 : Octonion F) - x :=
    eq_sub_of_add_eq ((add_comm _ _).trans (trace_eq x))
  have z : star x * x = norm x • (1 : Octonion F) := by
    simpa using cancel x 1
  have e := cancel x y
  rw [h,sub_mul,smul_mul_assoc,one_mul] at z e
  have q := congrArg (fun t : Octonion F => t*y) z
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul] at q
  exact sub_right_injective (e.trans q.symm)

theorem right (x y : Octonion F) : (x*y)*y = x*(y*y) := by
  apply star_injective
  rw [star_mul,star_mul,star_mul,star_mul,left]

def composition (F : Type) [Field F] : Composition F (Octonion F) where
  re x := x.pair.1.re
  norm := norm
  trace := trace_eq
  norm_eq := norm_eq
  norm_mul := norm_mul
  scalar := scalar
  left := left
  right := right

end
end ACSP.Cayley.Octonion
