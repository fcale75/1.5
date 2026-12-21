import ACSP.QuaternionPlaces

/-!
# Choosing a pure multiplier

For any quaternion a, take a nonzero pure quaternion p orthogonal
to the pure part of a. Then p a is pure as well.
-/
namespace ACSP.Hermitian.Isotropic
open scoped Quaternion
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]

def PureFactor (D : Type) [DivisionRing D] [StarRing D] : Prop :=
  ∀ a : D, ∃ p : D, p ≠ 0 ∧ star p = -p ∧ star (p*a) = -(p*a)

private theorem zero_re {a b : F} {x : ℍ[F,a,b]} (h : x.re = 0) : star x = -x := by
  ext <;> simp [h]

private theorem coordinates {a b : F} (x : ℍ[F,a,b]) :
    ∃ y : ℍ[F,a,b], y ≠ 0 ∧ y.re = 0 ∧ (y*x).re = 0 := by
  by_cases e : a*x.imI = 0
  · refine ⟨⟨0,1,0,0⟩,fun h => one_ne_zero (congrArg QuaternionAlgebra.imI h),rfl,?_⟩
    simp [QuaternionAlgebra.re_mul,e]
  refine ⟨⟨0,b*x.imJ,-(a*x.imI),0⟩,fun h => neg_ne_zero.mpr e (congrArg QuaternionAlgebra.imJ h),
    rfl,?_⟩
  simp [QuaternionAlgebra.re_mul]
  ring

theorem pureFactor (B : QuaternionModel F D) : PureFactor D := by
  intro x
  obtain ⟨y,ny,sy,sxy⟩ := coordinates (B.equiv x)
  refine ⟨B.equiv.symm y,(map_ne_zero_iff _ B.equiv.symm.injective).mpr ny,
    B.equiv.injective ?_,B.equiv.injective ?_⟩
  · rw [B.conj,map_neg,AlgEquiv.apply_symm_apply,zero_re sy]
  rw [B.conj,map_neg,map_mul,AlgEquiv.apply_symm_apply,zero_re sxy]

end ACSP.Hermitian.Isotropic
