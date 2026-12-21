import ACSP.CurveCoordinateDual
import ACSP.Duality

/-! # The alternating pairing on division points in a Tate basis

The second argument is an integral Tate vector. The first is the point
defined by a rational Tate vector. Alternation determines every value
from the single character obtained by pairing the two basis vectors.
-/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Matrix
open scoped Matrix Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {p : ℕ} [hp : Fact p.Prime] (T : PrimeTate w p)
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p
local notation "e₀" => (![1,0] : Fin 2 → ℚ_[p])
local notation "e₁" => (![0,1] : Fin 2 → ℚ_[p])

structure CurveWeil where
  test : ∀ y : V, IntegralRow O y → Points k →+ Additive kˣ
  add : ∀ y z hy hz h x, test (y+z) h (T.point x) =
    test y hy (T.point x) + test z hz (T.point x)
  alt : ∀ y hy (a : ℚ_[p]), test y hy (T.point (a • y)) = 0
  nontrivial : ∃ (x y : V) (_ : IntegralRow O x) (hy : IntegralRow O y),
    test y hy (T.point ((p : ℚ_[p])⁻¹ • x)) ≠ 0

namespace CurveWeil
variable {T : PrimeTate w p} (W : CurveWeil T)

theorem first : IntegralRow O e₀ := by intro i; fin_cases i <;> simp
theorem second : IntegralRow O e₁ := by intro i; fin_cases i <;> simp

theorem skew (x y : V) (hx : IntegralRow O x) (hy : IntegralRow O y) (a : ℚ_[p]) :
    W.test y hy (T.point (a • x)) = - W.test x hx (T.point (a • y)) := by
  have h := W.alt (x+y) (fun i => (O).add_mem (hx i) (hy i)) a
  rw [W.add x y hx hy (fun i => (O).add_mem (hx i) (hy i)) (a • (x+y)),smul_add,map_add,map_add,map_add,W.alt,W.alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

def character : ℚ_[p] →+ Additive kˣ :=
  ((W.test e₁ second).comp T.point).comp
    (LinearMap.toSpanSingleton ℚ_[p] (V) e₀).toAddMonoidHom

theorem expand (x : V) : x = x 0 • e₀ + x 1 • e₁ := by
  ext i
  fin_cases i <;> simp

theorem formula (x y : V) (hy : IntegralRow O y) :
    W.test y hy (T.point x) = W.character (x 0 * y 1 - x 1 * y 0) := by
  conv_lhs => rw [expand x]
  rw [map_add,map_add,W.skew _ _ first hy,W.skew _ _ second hy]
  have split (a : ℚ_[p]) : a • y = (a*y 0) • e₀ + (a*y 1) • e₁ := expand (a • y)
  rw [split,split,map_add,map_add,map_add,map_add,W.alt,W.alt,zero_add,add_zero,
    W.skew _ _ second first,neg_neg,map_sub,sub_eq_add_neg]
  rfl

variable [IsAlgClosed k] (nz : (p : k) ≠ 0)

theorem parameter :
    ∃ u : O, ∀ z, W.character z = rationalAdditive p nz (z * u.val) := by
  let D := Picard.padic_data (Picard.padic_conductor (t := p) nz).choose_spec.choose_spec
  let _ : CompactSpace O := PadicInt.compactSpace p
  obtain ⟨u,h⟩ := Duality.integral (O) (rationalCharacter p nz)
    (fun z => (W.character z).toMul) D.lc D.add
    (fun a b => congrArg Additive.toMul (map_add W.character a b))
    (fun z f => (rationalCharacter_kernel p nz z).mp (by simpa using f 1))
    (by
      intro z hz
      have h : T.point (z • e₀) = 0 :=
        (T.kernel _).mpr (fun i => (O).mul_mem hz (first i))
      change ((W.test e₁ second) (T.point (z • e₀))).toMul = 1
      rw [h,map_zero]
      rfl)
  exact ⟨u, fun z => congrArg Additive.ofMul (h z).symm⟩

theorem unit_parameter :
    ∃ u : (O)ˣ, ∀ z, W.character z = rationalAdditive p nz (z * u.val.val) := by
  obtain ⟨u,h⟩ := W.parameter nz
  suffices hu : IsUnit u from ⟨hu.unit,h⟩
  apply Picard.residue_unit
  intro zero
  obtain ⟨a,ha⟩ := Picard.residue_divisible u zero
  obtain ⟨x,y,hx,hy,ne⟩ := W.nontrivial
  apply ne
  rw [W.formula,h]
  apply congrArg Additive.ofMul
  apply (rationalCharacter_kernel p nz _).mpr
  have e : u.val = (p : ℚ_[p]) * a.val := by
    rw [ha,PadicInt.coe_mul,PadicInt.coe_natCast]
  rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul, mul_assoc, mul_assoc,
    ← mul_sub, mul_mul_mul_comm,inv_mul_cancel₀ (Picard.padic_nz p),one_mul]
  exact (O).mul_mem ((O).sub_mem ((O).mul_mem (hx 0) (hy 1))
    ((O).mul_mem (hx 1) (hy 0))) a.property

def plane : PlaneForm O :=
  PlaneForm.determinant (W.unit_parameter nz).choose

theorem plane_eq (x y : V) (hy : IntegralRow O y) :
    W.test y hy (T.point x) = rationalAdditive p nz ((W.plane nz).form x y) := by
  rw [W.formula,(W.unit_parameter nz).choose_spec,mul_comm]
  rfl

end CurveWeil
end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
