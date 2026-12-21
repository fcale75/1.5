import ACSP.CurveDivisionBasis

/-! # Integral coordinates at successive prime powers -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {p : ℕ}

namespace DivisionBasis
variable (T : DivisionBasis k p)


def combine (n : ℕ) : (Fin 2 → ℤ) →+ Points k where
  toFun z := ∑ i, z i • T.e n i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

theorem down (m n : ℕ) (i : Fin 2) : p^m • T.e (n+m) i = T.e n i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,mul_smul,← Nat.add_assoc,T.step,ih]

theorem down_sum (m n : ℕ) (z : Fin 2 → ℤ) :
    p^m • T.combine (n+m) z = T.combine n z := by
  change p^m • (∑ i, z i • T.e (n+m) i) = ∑ i, z i • T.e n i
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm,T.down]

theorem killed (n : ℕ) (z : Fin 2 → ℤ) : p^n • T.combine n z = 0 := by
  simpa [combine,T.zero] using T.down_sum n 0 z

theorem step_sum (n : ℕ) (z : Fin 2 → ℤ) :
    T.combine (n+1) (fun i => (p : ℤ)*z i) = T.combine n z := by
  have h : (fun i => (p : ℤ)*z i) = p • z := by ext; simp
  rw [h,map_nsmul]
  simpa using T.down_sum 1 n z

theorem integral_kernel (n : ℕ) (z : Fin 2 → ℤ) :
    T.combine n z = 0 ↔ ∀ i, (p : ℤ)^n ∣ z i := by
  induction n generalizing z with
  | zero => simp [combine,T.zero]
  | succ n ih =>
    constructor
    · intro h
      have h₁ : T.combine 1 z = 0 := by
        rw [← T.down_sum n,add_comm 1,h,smul_zero]
      choose y hy using T.independent z h₁
      have z' : z = fun i => (p : ℤ)*y i := funext hy
      rw [z',T.step_sum] at h
      intro i
      rw [hy,pow_succ']
      exact mul_dvd_mul_left _ ((ih y).mp h i)
    · intro h
      choose y hy using h
      have eq : z = fun i => (p : ℤ)*((p : ℤ)^n * y i) := by
        ext i
        rw [hy i,pow_succ',mul_assoc]
      rw [eq,T.step_sum,ih]
      exact fun i => dvd_mul_right _ _

theorem same (n : ℕ) (z y : Fin 2 → ℤ) :
    T.combine n z = T.combine n y ↔ ∀ i, (p : ℤ)^n ∣ z i - y i := by
  rw [← sub_eq_zero,← map_sub,T.integral_kernel]
  rfl

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
