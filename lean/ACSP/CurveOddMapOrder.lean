import ACSP.CurveOddCoordinates

/-! # Pole orders of the three homogeneous coordinates -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

def D := incl k M.s
def U := incl k M.a
def V := incl k M.r + yy k * M.D^3

theorem order_D : order M.D + 1 = p^2 := by rw [D,order_incl,M.den]
theorem order_U : order M.U = 2*p^2 := by rw [U,order_incl,M.degree]

theorem order_V : order M.V = 3*p^2 := by
  have h := order_expr M.r (M.s^3)
  rw [norm_degree (pow_ne_zero 3 M.nz),natDegree_pow] at h
  have d := M.den
  have b := M.bound
  rw [V,D,← map_pow]
  exact h.trans (by omega)

theorem U_ne : M.U ≠ 0 := by
  intro e
  have q := M.order_U
  rw [e,order_zero] at q
  have := M.den
  omega

theorem V_ne : M.V ≠ 0 := by
  intro e
  have q := M.order_V
  rw [e,order_zero] at q
  have := M.den
  omega

variable {x y z t : k}

theorem killed (h : (E k).toAffine.Nonsingular x y) (e : p • Point.some x y h = 0) :
    M.s.eval x = 0 ∧ value h M.U ≠ 0 ∧ value h M.V ≠ 0 := by
  have f := M.formula x y h
  rw [e] at f
  obtain ⟨l,ne,ea,es⟩ := f
  change M.a.eval x = l*1 at ea
  change (M.s^2).eval x = l*0 at es
  rw [mul_one] at ea
  rw [eval_pow,mul_zero] at es
  have s := eq_zero_of_pow_eq_zero es
  have r := congrArg (eval x) M.relation
  simp only [eval_add,eval_mul,eval_pow,s,zero_pow (by decide : 3 ≠ 0),zero_mul,
    zero_pow (by decide : 6 ≠ 0),mul_zero,add_zero,ea] at r
  have v : M.r.eval x ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide)] at r
    exact pow_ne_zero 3 ne r.symm
  rw [U,V,D,← map_pow,← expr,value_expr]
  have a : value h (incl k M.a) = M.a.eval x := subst_incl ..
  rw [a,ea,eval_pow,s,zero_pow (by decide),mul_zero,add_zero]
  exact ⟨rfl,ne,v⟩

theorem finite_value (h : (E k).toAffine.Nonsingular x y) (g : (E k).toAffine.Nonsingular z t)
    (e : p • Point.some x y h = Point.some z t g) :
    M.s.eval x ≠ 0 ∧ value h M.U = M.s.eval x ^ 2 * z ∧ value h M.V = M.s.eval x ^ 3 * t := by
  have f := M.formula x y h
  rw [e] at f
  obtain ⟨l,ne,ea,es⟩ := f
  rw [Abscissa.num] at ea
  rw [eval_pow,Abscissa.den,mul_one] at es
  have ns : M.s.eval x ≠ 0 := fun z => ne (by rw [← es,z,zero_pow (by decide)])
  rw [U,V,D,← map_pow,← expr,value_expr]
  have a : value h (incl k M.a) = M.a.eval x := subst_incl ..
  rw [a,ea,es,eval_pow,M.changeY h g e]
  exact ⟨ns,rfl,by grind⟩

end OddMap

end
end ACSP.Inversion.HamiltonCurve.Pole
