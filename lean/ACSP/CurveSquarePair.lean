import ACSP.CurveWeilValue

/-! # Computing the pairing after dividing one argument -/
namespace ACSP.Inversion.HamiltonCurve.CurveSections
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {p : ℕ}
    (D : CurveSections k p)

theorem divide_left (odd : Odd p) {n : ℕ} (r : ℕ) {s y : Points k}
    (hs : p^(n+r) • s = 0) (hy : p^n • y = 0) :
    (D.level n).pair (p^r • s) y = (D.level (n+r)).pair s y := by
  induction r generalizing s with
  | zero => rw [Nat.add_zero,pow_zero,one_smul]
  | succ r ih =>
    have a : p^(n+r) • y = 0 := by rw [pow_add,mul_comm,mul_smul,hy,smul_zero]
    rw [← Nat.add_assoc] at hs ⊢
    have b := down hs
    rw [pow_succ,mul_smul,ih b, (D.level _).skew a b, D.step odd a hs,
      (D.level _).skew hs (up a),neg_neg]

theorem square_pair (odd : Odd p) {n : ℕ} {s x y : Points k}
    (hx : p^n • x = 0) (hy : p^n • y = 0) (hs : p^n • s = x) :
    (D.level n).pair x y = (D.level (n+n)).pair s y := by
  have a : p^(n+n) • s = 0 := by rw [pow_add,mul_smul,hs,hx]
  exact hs ▸ D.divide_left odd n a hy

end
end ACSP.Inversion.HamiltonCurve.CurveSections
