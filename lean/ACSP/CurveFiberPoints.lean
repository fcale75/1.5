import ACSP.CurveFiber

/-! # Each simple root gives exactly one point in the fiber -/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

namespace Abscissa


namespace Multiple
variable {m : ℕ} (A : Multiple k m) {a b : k} (h : (E k).toAffine.Nonsingular a b)
local notation "Q" => Affine.Point.some a b h

theorem point_root {P : Points k} (hp : m • P = Q) : num P ∈ (A.fiber a).rootSet k := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def,smul_zero] at hp
    exact (Affine.Point.some_ne_zero h hp.symm).elim
  | some x y hx =>
    apply (A.root_iff a hx).mpr
    rw [hp]
    exact (mul_one a).symm

def abscissa : {P : Points k // m • P = Q} → (A.fiber a).rootSet k :=
  fun P => ⟨num P.val,A.point_root h P.property⟩

theorem injective : Function.Injective (A.abscissa h) := by
  rintro ⟨P,hp⟩ ⟨R,hr⟩ e
  have eq : num P = num R := congrArg Subtype.val e
  apply Subtype.ext
  have nz (T : Points k) (ht : m • T = Q) : T ≠ 0 :=
    fun hz => Affine.Point.some_ne_zero h (by rw [← ht,hz,smul_zero])
  cases R with
  | zero => exact (nz _ hr rfl).elim
  | some x y hx =>
    have d : den P = 1 := by
      cases P with
      | zero => exact (nz _ hp rfl).elim
      | some _ _ _ => rfl
    rcases from_num hx (P := P) (by rw [d,mul_one]; exact eq) with e|e
    · exact e
    rw [e,smul_neg,hr] at hp
    exact (Affine.Point.some_ne_zero h (two _ (by exact neg_eq_iff_add_eq_zero.mp hp))).elim

theorem surjective [IsAlgClosed k] : Function.Surjective (A.abscissa h) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := all_x x
  let P := Affine.Point.some x y hy
  rcases from_num h ((A.root_iff a hy).mp hx) with e|e
  · exact ⟨⟨P,e⟩,rfl⟩
  have eq : m • (-P) = Q := by unfold P; rw [smul_neg,e,neg_neg]
  exact ⟨⟨-P,eq⟩,Subtype.ext (neg P).1⟩

def points [IsAlgClosed k] : {P : Points k // m • P = Q} ≃ (A.fiber a).rootSet k :=
  Equiv.ofBijective _ ⟨A.injective h,A.surjective h⟩

end Multiple

end Abscissa
end
end ACSP.Inversion.HamiltonCurve
