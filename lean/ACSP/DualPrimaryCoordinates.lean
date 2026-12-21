import ACSP.DualPointGroup

/-! # Testing additive assertions on the primary parts of the dual coordinates -/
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
set_option maxHeartbeats 1800000


theorem primary_induction {D : Type} [AddCommGroup D] (R : D → Prop)
    (sum : ∀ x y, R x → R y → R (x+y))
    (prime : ∀ p n : ℕ, p.Prime → Odd p → ∀ x, p^n • x = 0 → R x)
    {m : ℕ} (odd : Odd m) (x : D) (hx : m • x = 0) : R x := by
  induction m using Nat.recOnPrimeCoprime generalizing x with
  | zero => exact (odd.pos.ne' rfl).elim
  | prime_pow p n hp =>
    by_cases e : n = 0
    · subst n
      rw [pow_zero,one_smul] at hx
      subst x
      exact prime 3 0 (by decide) (by decide) _ (smul_zero _)
    have op : Odd p := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
      rw [pow_succ,Nat.odd_mul] at odd
      exact odd.2
    exact prime p n hp op x hx
  | coprime a b _ _ co ia ib =>
    rw [Nat.odd_mul] at odd
    have split : a.gcdA b • (a • x) + a.gcdB b • (b • x) = x := by
      have g := Nat.gcd_eq_gcd_ab a b
      rw [co.gcd_eq_one,Nat.cast_one] at g
      rw [← natCast_zsmul,← natCast_zsmul,← mul_smul,← mul_smul,← add_smul,
        mul_comm (a.gcdA b),mul_comm (a.gcdB b),← g,one_smul]
    rw [← split]
    refine sum _ _ (ib odd.2 _ ?_) (ia odd.1 _ ?_)
    · rw [smul_comm b,← mul_smul,mul_comm,hx,smul_zero]
    · rw [smul_comm a,← mul_smul,hx,smul_zero]

variable [Fintype J] [DecidableEq J] [Nonempty J] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem dual_induction (R : q.Dual → Prop)
    (sum : ∀ x y, R x → R y → R (x+y))
    (prime : ∀ s p n, Nat.Prime p → Odd p → ∀ x : Points k, p^n • x = 0 →
      R (q.dualCoordinate s x)) (y : q.Dual) : R y := by
  obtain ⟨P,rfl⟩ := q.dual_onto y
  obtain ⟨m,odd,h⟩ := power_odd P
  have single (s : J) (x : Points k) (e : m • x = 0) : R (q.dualCoordinate s x) := by
    apply primary_induction (fun z => R (q.dualCoordinate s z)) _ (prime s) odd x e
    intro a b u v
    rw [map_add]
    exact sum _ _ u v
  have zero : R 0 := by simpa using single (Classical.arbitrary J) 0 (smul_zero _)
  have eq : (∑ s, q.dualCoordinate s (P s)) = q.dualMap P := by
    change (∑ s, q.dualMap (Pi.single s (P s))) = _
    rw [← map_sum]
    congr 1
    ext t
    rw [Finset.sum_apply,Finset.sum_eq_single t,Pi.single_eq_same]
    · intro i _ he
      rw [Pi.single_eq_of_ne (Ne.symm he)]
    · simp
  rw [← eq]
  exact Finset.sum_induction _ R sum zero (fun s _ => single s _ (congrFun h s))
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
