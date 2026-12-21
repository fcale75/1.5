import ACSP.CurvePolynomialSections

/-! # The pole order in the affine coordinate ring -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] {n : ℕ}

abbrev R (k : Type) [Field k] := (E k).toAffine.CoordinateRing

def incl (k : Type) [Field k] : k[X] →+* R k :=
  (CoordinateRing.mk (E k).toAffine).comp C

def xx (k : Type) [Field k] : R k := incl k X
def yy (k : Type) [Field k] : R k := CoordinateRing.mk (E k).toAffine X
def scalar (k : Type) [Field k] : k →+* R k := (incl k).comp C

theorem curve_eq (k : Type) [Field k] :
    yy k ^ 2 + yy k = xx k ^ 3 := by
  have e : (E k).toAffine.polynomial =
      (X : k[X][X]) ^ 2 + X - C ((X : k[X])^3) := by
    simp [Affine.polynomial,E,toAffine]
  have h : CoordinateRing.mk (E k).toAffine (E k).toAffine.polynomial = 0 :=
    AdjoinRoot.mk_self
  have hh := (congrArg (CoordinateRing.mk (E k).toAffine) e.symm).trans h
  rw [map_sub,map_add,map_pow,map_pow C,map_pow,sub_eq_zero] at hh
  exact hh

def expr (A B : k[X]) := incl k A + yy k * incl k B

theorem expr_smul (A B : k[X]) :
    expr A B = A • (1 : R k) + B • CoordinateRing.mk (E k).toAffine X := by
  rw [CoordinateRing.smul,CoordinateRing.smul,mul_one,mul_comm]
  rfl

theorem represent (v : R k) : ∃ A B : k[X], expr A B = v := by
  obtain ⟨A,B,e⟩ := CoordinateRing.exists_smul_basis_eq v
  exact ⟨A,B,(expr_smul A B).trans e⟩

def order (v : R k) := (Algebra.norm k[X] v).natDegree

variable [CharP k 2]

theorem expr_norm (A B : k[X]) :
    Algebra.norm k[X] (expr A B) = normPoly A B := by
  rw [expr_smul,CoordinateRing.norm_smul_basis]
  simp [E,toAffine,sub_eq_add_neg,CharTwo.neg_eq,normPoly,add_comm,add_assoc,mul_comm]

theorem order_expr (A B : k[X]) :
    order (expr A B) = (normPoly A B).natDegree := by rw [order,expr_norm]

theorem order_incl (A : k[X]) : order (incl k A) = 2*A.natDegree := by
  have h := order_expr A 0
  simpa [expr,normPoly,natDegree_pow] using h

theorem norm_ne {v : R k} (ne : v ≠ 0) : Algebra.norm k[X] v ≠ 0 := by
  obtain ⟨A,B,rfl⟩ := represent v
  rw [expr_norm,Ne,norm_zero]
  rintro ⟨rfl,rfl⟩
  exact ne (by simp [expr])

theorem order_mul {u v : R k} (hu : u ≠ 0) (hv : v ≠ 0) :
    order (u*v) = order u + order v := by
  unfold order
  rw [map_mul,natDegree_mul (norm_ne hu) (norm_ne hv)]

theorem order_mono {u v : R k} (h : u ∣ v) (ne : v ≠ 0) : order u ≤ order v := by
  obtain ⟨w,rfl⟩ := h
  rw [order_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
  exact Nat.le_add_right _ _

end
end ACSP.Inversion.HamiltonCurve.Pole
