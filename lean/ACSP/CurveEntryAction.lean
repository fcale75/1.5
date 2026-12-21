import ACSP.CurveRationalEntry
import ACSP.CurveOddTorsion
import ACSP.CurveOddOrder

/-! # A rational quaternion determines its action on geometric points -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem curve_divide {n : ℕ} (hn : n ≠ 0) (x : Points k) :
    ∃ y : Points k, n • y = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m,rfl⟩|o
    · obtain ⟨_,⟨r,rfl⟩,eq⟩ := point_odd x
      rw [add_smul,one_smul,mul_smul] at eq
      obtain ⟨y,hy⟩ := ih m (by omega) (by omega) (-(r • x))
      exact ⟨y,by rw [← two_mul,mul_smul,hy,smul_neg,eq_neg_of_add_eq_zero_left eq,neg_neg]⟩
    exact HamiltonCurve.divide_odd o x

theorem curveEntry.action {w : Omega k} {f g : Points k → Points k} {a : Rational}
    (h : curveEntry w f a) (h' : curveEntry w g a) : f = g := by
  obtain ⟨n,hn,r,hr,u⟩ := h
  obtain ⟨m,hm,s,hs,v⟩ := h'
  have eq : m • r = n • s := by
    apply integer_injective
    rw [map_nsmul,map_nsmul,hr,hs,smul_comm m n]
  funext x
  obtain ⟨y,rfl⟩ := curve_divide (mul_ne_zero hn hm) x
  have e := congrArg (fun t : ℍ[ℤ] => w.integral t y) eq
  rw [map_nsmul,map_nsmul] at e
  change m • w.integral r y = n • w.integral s y at e
  rw [← map_nsmul,← map_nsmul,u,v,← mul_smul,← mul_smul,mul_comm m n] at e
  exact e

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
