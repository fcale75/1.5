import ACSP.DualPairMatrix

/-! # Adjoint stability of the annihilator condition at every odd level -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [DecidableEq J] (w : Omega k)
local notation "Mat" => Matrix J J Rational
local notation "ι" => integerMatrix J
local notation "ρ" => Omega.powerAction w J

local notation "R" => q.isogeny.toPower

theorem primary_adjoint {p n : ℕ} [Fact p.Prime] (odd : Odd p) (a : Matrix J J ℍ[ℤ])
    (kill : ∀ x : X, p^n • x = 0 → q.dualReturn (ρ a (R x)) = 0)
    (y : X) (hy : p^n • y = 0) : q.dualReturn (ρ (star a) (R y)) = 0 := by
  have hr (x : X) (h : p^n • x = 0) : p^n • R x = 0 := by rw [← map_nsmul,h,map_zero]
  have hm (b : Matrix J J ℍ[ℤ]) (x : X) (h : p^n • x = 0) :
      p^n • ρ b (R x) = 0 := by rw [← map_nsmul,hr x h,map_zero]
  apply (q.dual_orthogonal odd (hm _ y hy)).mpr
  intro x hx
  have e := (q.dual_orthogonal odd (hm a x hx)).mp (kill x hx) y hy
  rw [matrix_pair w odd a (hr x hx) (hr y hy),neg_eq_zero] at e
  exact e

theorem odd_adjoint {m : ℕ} (odd : Odd m) (a : Matrix J J ℍ[ℤ])
    (kill : ∀ x : X, m • x = 0 → q.dualReturn (ρ a (R x)) = 0)
    (y : X) (hy : m • y = 0) : q.dualReturn (ρ (star a) (R y)) = 0 := by
  induction m using Nat.recOnPrimeCoprime generalizing y with
  | zero => exact (odd.pos.ne' rfl).elim
  | prime_pow p n prime =>
    by_cases eq : n = 0
    · rw [eq,pow_zero,one_smul] at hy
      rw [hy,map_zero,map_zero,map_zero]
    have : Fact p.Prime := ⟨prime⟩
    have op : Odd p := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero eq
      rw [pow_succ,Nat.odd_mul] at odd
      exact odd.2
    exact q.primary_adjoint w op a kill y hy
  | coprime b c _ _ co ib ic =>
    rw [Nat.odd_mul] at odd
    have u := ib odd.1 (fun x h => kill x (by rw [mul_comm,mul_smul,h,smul_zero]))
      (c • y) (by rw [← mul_smul,hy])
    have v := ic odd.2 (fun x h => kill x (by rw [mul_smul,h,smul_zero]))
      (b • y) (by rw [← mul_smul,mul_comm,hy])
    rw [map_nsmul,map_nsmul,map_nsmul] at u v
    have dv : addOrderOf (q.dualReturn (ρ (star a) (R y))) ∣ 1 := by
      rw [← co.gcd_eq_one]
      exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero v) (addOrderOf_dvd_of_nsmul_eq_zero u)
    exact (one_smul ℕ _).symm.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
