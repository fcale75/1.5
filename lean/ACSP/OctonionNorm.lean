import ACSP.OctonionProduct

/-! # Multiplicativity of the eight-square norm -/
namespace ACSP.Cayley.Octonion
open scoped Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "P" => ℍ[F] × ℍ[F]

open Quaternion

def norm (x : Octonion F) := normSq x.pair.1 + normSq x.pair.2

theorem trace_cycle (a b : ℍ[F]) : (a*b).re = (b*a).re := by
  rw [re_mul,re_mul]
  ring

theorem norm_mul (x y : Octonion F) : norm (x*y) = norm x * norm y := by
  let a := x.pair.1
  let b := x.pair.2
  let c := y.pair.1
  let d := y.pair.2
  change normSq (a*c - star d*b) + normSq (d*a + b*star c) =
    (normSq a + normSq b)*(normSq c + normSq d)
  have cross : (a*c*(star b*d)).re = (d*a*(c*star b)).re := by
    rw [← mul_assoc,trace_cycle _ d]
    simp only [mul_assoc]
  rw [sub_eq_add_neg,normSq_add,normSq_add,normSq_neg,star_neg,star_mul,star_mul,
    star_star,star_star,mul_neg,re_neg,cross]
  simp only [map_mul,normSq_star]
  ring

theorem trace_eq (x : Octonion F) :
    x + star x = (2*x.pair.1.re) • (1 : Octonion F) := by
  change x.pair + conj x.pair = (2*x.pair.1.re) • ((1,0) : P)
  apply Prod.ext
  · change x.pair.1 + star x.pair.1 = (2*x.pair.1.re) • (1 : ℍ[F])
    rw [self_add_star',← coe_mul_eq_smul,mul_one]
  exact (add_neg_cancel _).trans (smul_zero _).symm

theorem norm_eq (x : Octonion F) : x * star x = norm x • (1 : Octonion F) := by
  change product x.pair (conj x.pair) = norm x • ((1,0) : P)
  apply Prod.ext
  · change x.pair.1 * star x.pair.1 - star (-x.pair.2) * x.pair.2 = norm x • (1 : ℍ[F])
    rw [self_mul_star,star_neg,neg_mul,sub_neg_eq_add,star_mul_self,
      ← coe_mul_eq_smul,mul_one,norm,coe_add]
  simp [product,conj]

end
end ACSP.Cayley.Octonion
