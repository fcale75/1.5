import ACSP.CurvePoleBounds

/-! # The leading value at infinity of a translated numerator -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b c : k} {m : ℕ} {v w : R k}

def lower (n : ℕ) (v : R k) : Prop := v = 0 ∨ order v < n

theorem lower.add (hv : lower n v) (hw : lower n w) : lower n (v+w) := by
  rcases hv with rfl|hv
  · rwa [zero_add]
  rcases hw with rfl|hw
  · exact Or.inr (by rwa [add_zero])
  exact Or.inr ((order_add (Nat.le_sub_one_of_lt hv) (Nat.le_sub_one_of_lt hw)).trans_lt
    (by omega))

omit [CharP k 2] in
theorem lower.mul (hv : lower n v) (hw : order w ≤ m) : lower (n+m) (v*w) := by
  rcases hv with rfl|hv
  · exact Or.inl (zero_mul _)
  exact Or.inr ((order_prod _ _).trans_lt (Nat.add_lt_add_of_lt_of_le hv hw))

def leading (a : k) (n : ℕ) (v : R k) (c : k) : Prop :=
  lower (2*n) (v - scalar k c * dx a ^ n)

theorem leading.bound (hv : leading a n v c) : order v ≤ 2*n := by
  have h : order (scalar k c * dx a ^ n) ≤ 2*n := by
    refine (order_prod _ _).trans ?_
    rw [order_scalar,order_dx,zero_add]
  rcases hv with e|e
  · rwa [sub_eq_zero.mp e]
  simpa using order_add e.le h

theorem leading.add (hv : leading a n v b) (hw : leading a n w c) :
    leading a n (v+w) (b+c) := by
  unfold leading at *
  rw [map_add,add_mul,add_sub_add_comm]
  exact hv.add hw

theorem leading.mul (hv : leading a n v b) (hw : leading a m w c) :
    leading a (n+m) (v*w) (b*c) := by
  have hw' := hw.bound
  have h : order (scalar k b * dx a ^ n) ≤ 2*n := by
    refine (order_prod _ _).trans ?_
    rw [order_scalar,order_dx,zero_add]
  unfold leading at *
  have l := hv.mul hw'
  have r := hw.mul h
  rw [add_comm (2*m)] at r
  rw [map_mul,pow_add,mul_add,show v*w - scalar k b * scalar k c * (dx a ^ n * dx a ^ m) =
    (v - scalar k b * dx a ^ n) * w + (w - scalar k c * dx a ^ m) * (scalar k b * dx a ^ n)
    by ring]
  exact l.add r

theorem leading.drop (hv : leading a n v c) (pos : 0 < n) :
    order v < 2*n ↔ c = 0 := by
  constructor
  · intro lt
    by_contra ne
    have nz : scalar k c ≠ 0 := (map_ne_zero_iff (scalar k) (scalar k).injective).mpr ne
    have d := order_mul nz (pow_ne_zero n (dx_ne a))
    rw [order_scalar,order_dx,zero_add] at d
    rcases hv with e|e
    · rw [sub_eq_zero.mp e,d] at lt
      omega
    have le := order_sub (Nat.le_sub_one_of_lt lt) (Nat.le_sub_one_of_lt e)
    rw [sub_sub_cancel,d] at le
    omega
  · rintro rfl
    simp only [leading,map_zero,zero_mul,sub_zero,lower] at hv
    rcases hv with rfl|e
    · rw [order_zero]; omega
    exact e

end
end ACSP.Inversion.HamiltonCurve.Pole
