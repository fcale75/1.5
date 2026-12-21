import ACSP.CurvePairGenerator

/-! # Quaternion conjugation is adjoint to the action on torsion -/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Pole
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {w : Omega k}
    {p : ℕ} [Fact p.Prime] (T : PrimeTate w p)

open Matrix SplitUnitary
open scoped Matrix
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p
variable {n : ℕ} (odd : Odd p) {P Q : Points k}
local notation "L" => CurveSections.level (polynomialSections k p odd) n

open scoped Quaternion
open LineTate

omit [CharP k 2] [IsAlgClosed k] [Fact p.Prime] in
theorem killed_map (g : AddMonoid.End (Points k)) (h : p^n • P = 0) :
    p^n • g P = 0 := by rw [← map_nsmul,h,map_zero]

theorem pair_zero_left (j : p^n • Q = 0) : (L).pair 0 Q = 0 := by
  simpa using (L).multiple (x := 0) (smul_zero _) j 0

theorem pair_zero_right (h : p^n • P = 0) : (L).pair P 0 = 0 := by
  rw [(L).skew (smul_zero _) h,pair_zero_left odd h,neg_zero]

theorem pair_minus_left (h : p^n • P = 0) (j : p^n • Q = 0) :
    (L).pair (-P) Q = -(L).pair P Q := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← (L).add_left (x := -P) (by rw [smul_neg,h,neg_zero]) h j,neg_add_cancel,
    pair_zero_left odd j]

theorem pair_minus_right (h : p^n • P = 0) (j : p^n • Q = 0) :
    (L).pair P (-Q) = -(L).pair P Q := by
  rw [(L).skew (x := -Q) (by rw [smul_neg,j,neg_zero]) h,pair_minus_left odd j h,
    (L).skew h j,neg_neg]

variable (w) (n) in
def pairedOrder : Subring ℍ[ℤ] where
  carrier := {a | ∀ P Q : Points k, p^n • P = 0 → p^n • Q = 0 →
    (L).pair (w.integral a P) Q = (L).pair P (w.integral (star a) Q)}
  zero_mem' := by
    intro P Q h j
    rw [map_zero,star_zero,map_zero]
    change (L).pair 0 Q = (L).pair P 0
    rw [pair_zero_left odd j,pair_zero_right odd h]
  one_mem' := by
    intro P Q h j
    rw [map_one,star_one,map_one]
    rfl
  neg_mem' := by
    intro a e P Q h j
    rw [map_neg,star_neg,map_neg]
    change (L).pair (-(w.integral a P)) Q = (L).pair P (-(w.integral (star a) Q))
    rw [pair_minus_left odd (killed_map _ h) j,pair_minus_right odd h (killed_map _ j),e P Q h j]
  add_mem' := by
    intro a b e f P Q h j
    rw [map_add,star_add,map_add]
    change (L).pair (w.integral a P + w.integral b P) Q =
      (L).pair P (w.integral (star a) Q + w.integral (star b) Q)
    rw [(L).add_left (killed_map _ h) (killed_map _ h) j,
      (L).add_right h (killed_map _ j) (killed_map _ j),e P Q h j,f P Q h j]
  mul_mem' := by
    intro a b e f P Q h j
    rw [map_mul,star_mul,map_mul]
    change (L).pair (w.integral a (w.integral b P)) Q =
      (L).pair P (w.integral (star b) (w.integral (star a) Q))
    rw [e _ _ (killed_map _ h) j,f _ _ h (killed_map _ j)]

theorem generator_mem {A B : Two ℚ_[p]} (r : RowPair.Relations A B)
    (u : Shift k) (action : ∀ y, u.endomorphism (T.point y) = T.point (y ᵥ* A))
    {a : ℍ[ℤ]} (ha : w.integral a = u.endomorphism) (e : star a = -a) :
    a ∈ pairedOrder w n odd := by
  intro P Q h j
  rw [ha,e,map_neg,ha]
  change (L).pair (u.endomorphism P) Q = (L).pair P (-(u.endomorphism Q))
  have t : p^n • -(u.endomorphism Q) = 0 := by rw [smul_neg,killed_map _ j,neg_zero]
  have eq : u.endomorphism (-(u.endomorphism Q)) = Q := by
    rw [map_neg]
    change -((u.endomorphism * u.endomorphism) Q) = Q
    rw [u.square]
    exact neg_neg Q
  have f := T.generator_pair odd r _ action h t
  rw [eq] at f
  exact f

theorem order_pair (w : Omega k) (a : ℍ[ℤ]) (h : p^n • P = 0) (j : p^n • Q = 0) :
    (L).pair (w.integral a P) Q = (L).pair P (w.integral (star a) Q) := by
  let S := DivisionBasis.all_primes w p odd
  have hi := S.generator_mem (n := n) odd S.relations _ S.left (integral_i w)
    (by ext <;> simp [qi])
  have hj := S.generator_mem (n := n) odd S.relations.swap _ S.right (integral_j w)
    (by ext <;> simp [qj])
  exact generated (pairedOrder w n odd) hi hj a P Q h j

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
