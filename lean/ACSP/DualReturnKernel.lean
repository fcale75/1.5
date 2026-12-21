import ACSP.DualReturnOrthogonal

/-! # Bounding the kernel of the dual return map by the isogeny exponent -/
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

variable [Fintype J] [IsAlgClosed k]

theorem dual_killed_primary {p n : ℕ} [Fact p.Prime] (odd : Odd p)
    {P : J → Points k} (h : p^n • P = 0) (e : q.dualReturn P = 0) :
    q.isogeny.degree • P = 0 := by
  have hp : p^n • q.isogeny.degree • P = 0 := by rw [smul_comm,h,smul_zero]
  funext i
  apply divisor_perfect odd (show p^n • (q.isogeny.degree • P) i = 0 from congrFun hp i)
  intro Q hQ
  have g : p^n • (Pi.single i Q : J → Points k) = 0 := by
    funext j
    by_cases eq : j = i
    · subst j
      rw [Pi.smul_apply,Pi.single_eq_same,hQ,Pi.zero_apply]
    rw [Pi.smul_apply,Pi.single_eq_of_ne eq,smul_zero,Pi.zero_apply]
  have t := (q.dual_orthogonal odd h).mp e (q.φ (Pi.single i Q)) (by rw [← map_nsmul,g,map_zero])
  rw [q.return_forward,← sumPair_switch odd h g,sumPair_single odd hp] at t
  exact (value_level odd (show p^n • (q.isogeny.degree • P) i = 0 from congrFun hp i) hQ _).mpr t.symm

theorem dual_killed_odd {n : ℕ} (odd : Odd n) {P : J → Points k}
    (h : n • P = 0) (e : q.dualReturn P = 0) : q.isogeny.degree • P = 0 := by
  induction n using Nat.recOnPrimeCoprime generalizing P with
  | zero => exact (odd.pos.ne' rfl).elim
  | prime_pow p n prime =>
    by_cases eq : n = 0
    · rw [eq,pow_zero,one_smul] at h
      rw [h,smul_zero]
    have : Fact p.Prime := ⟨prime⟩
    have op : Odd p := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero eq
      rw [pow_succ,Nat.odd_mul] at odd
      exact odd.2
    exact q.dual_killed_primary op h e
  | coprime a b _ _ co ia ib =>
    rw [Nat.odd_mul] at odd
    have x := ia odd.1 (P := b • P) (by rw [← mul_smul,h]) (q.dualReturn.ker.nsmul_mem (show P ∈ q.dualReturn.ker from e) _)
    have y := ib odd.2 (P := a • P) (by rw [← mul_smul,mul_comm,h]) (q.dualReturn.ker.nsmul_mem (show P ∈ q.dualReturn.ker from e) _)
    rw [smul_comm] at x y
    have dv : addOrderOf (q.isogeny.degree • P) ∣ 1 := by
      rw [← co.gcd_eq_one]
      exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero y) (addOrderOf_dvd_of_nsmul_eq_zero x)
    simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem dual_killed {P : J → Points k} (e : q.dualReturn P = 0) :
    q.isogeny.degree • P = 0 := by
  obtain ⟨n,o,h⟩ := power_odd P
  exact q.dual_killed_odd o h e

theorem dual_finite : (q.dualReturn.ker : Set (J → Points k)).Finite :=
  (B.finite q.isogeny.degree q.isogeny.odd).subset fun _ h => q.dual_killed h

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
