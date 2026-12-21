import ACSP.CurvePoleSpecialization
import ACSP.CurveQuaternion

/-! # The Hamilton substitutions as maps of the affine coordinate ring -/
namespace ACSP.Inversion.HamiltonCurve.Shift
open Polynomial Pole
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (u : Shift k)

def abscissa : k[X] →+* R k := eval₂RingHom (scalar k) (xx k + scalar k u.a)

omit [CharP k 2] in
theorem abscissa_X : u.abscissa X = xx k + scalar k u.a := by
  simp [abscissa]

def second : R k := yy k + (scalar k u.a)^2 * xx k + scalar k u.b

theorem equation_ring : u.second ^ 2 + u.second = u.abscissa X ^ 3 := by
  have two : (2 : R k) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (scalar k) (CharTwo.two_eq_zero (R := k))
  have h := congrArg (scalar k) u.cube
  have e := congrArg (scalar k) u.trace
  rw [map_pow,map_one] at h
  rw [map_add,map_pow,map_one] at e
  rw [abscissa_X,second]
  have := curve_eq k
  grind

def ringMap : R k →+* R k := substRing u.abscissa u.second u.equation_ring

theorem ring_scalar (b : k) : u.ringMap (scalar k b) = scalar k b := by
  change u.ringMap (incl k (C b)) = _
  rw [ringMap,subst_incl]
  simp [abscissa]

theorem ring_point {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    (value h).comp u.ringMap = value (u.on_curve h) := by
  have hx : (value h).comp u.ringMap (xx k) = x + u.a := by
    rw [RingHom.comp_apply,ringMap,xx,subst_incl,abscissa_X,map_add,value_x,value_scalar]
  have hy : (value h).comp u.ringMap (yy k) = u.ordinate x y := by
    rw [RingHom.comp_apply,ringMap,subst_yy,second,map_add,map_add,map_mul,map_pow,
      value_scalar,value_scalar,value_x,value_y,ordinate]
  have eq : ((value h).comp u.ringMap).comp (incl k) =
      (value (u.on_curve h)).comp (incl k) := by
    apply Polynomial.ringHom_ext
    · intro b
      change value h (u.ringMap (scalar k b)) = value (u.on_curve h) (scalar k b)
      rw [ring_scalar,value_scalar,value_scalar]
    · exact hx.trans (value_x (u.on_curve h)).symm
  apply RingHom.ext
  intro g
  obtain ⟨A,B,rfl⟩ := represent g
  rw [expr,map_add,map_mul,map_add,map_mul,hy,value_y]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun eq A)
    (congrArg (u.ordinate x y * ·) (DFunLike.congr_fun eq B))

end
end ACSP.Inversion.HamiltonCurve.Shift
