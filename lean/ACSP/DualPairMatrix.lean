import ACSP.CurvePairOrder

/-! # The product pairing and conjugate transpose -/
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

variable {p n : ℕ} [Fact p.Prime] (odd : Odd p)
local notation "L" => CurveSections.level (polynomialSections k p odd) n

omit [Fintype J] [DecidableEq J] in
theorem pair_sum_left (s : Finset J) (f : J → Points k) {Q : Points k}
    (hf : ∀ i, p^n • f i = 0) (h : p^n • Q = 0) :
    (L).pair (∑ i ∈ s, f i) Q = ∑ i ∈ s, (L).pair (f i) Q := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,pair_zero_left odd h]
  | @insert i s hi ih =>
    have hs : p^n • ∑ j ∈ s, f j = 0 := by
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun j _ => hf j
    rw [Finset.sum_insert hi,Finset.sum_insert hi,(L).add_left (hf i) hs h,ih]

omit [DecidableEq J] in
theorem sumPair_skew {P Q : J → Points k} (h : p^n • P = 0) (g : p^n • Q = 0) :
    sumPair odd n Q P = -sumPair odd n P Q := by
  rw [sumPair,sumPair,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (L).skew (congrFun h j) (congrFun g j)

theorem matrix_pair (a : Matrix J J ℍ[ℤ]) {P Q : J → Points k}
    (h : p^n • P = 0) (g : p^n • Q = 0) :
    sumPair odd n (ρ a P) Q = -sumPair odd n (ρ (star a) Q) P := by
  change (∑ i, (L).pair (∑ j, w.integral (a i j) (P j)) (Q i)) =
    -(∑ j, (L).pair (∑ i, w.integral (star (a i j)) (Q i)) (P j))
  have hp (i : J) : p^n • P i = 0 := congrFun h i
  have hq (i : J) : p^n • Q i = 0 := congrFun g i
  have split (M : Matrix J J ℍ[ℤ]) (x y : J → Points k) (hx : ∀ i, p^n • x i = 0)
      (hy : ∀ i, p^n • y i = 0) :
      (∑ i, (L).pair (∑ j, w.integral (M i j) (x j)) (y i)) =
        ∑ i, ∑ j, (L).pair (w.integral (M i j) (x j)) (y i) :=
    Finset.sum_congr rfl fun i _ => pair_sum_left odd _ _ (fun j => killed_map _ (hx j)) (hy i)
  rw [split a P Q hp hq,split (fun j i => star (a i j)) Q P hq hp,Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [order_pair odd w _ (hp j) (hq i),(L).skew (hp j) (killed_map _ (hq i)),neg_neg]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
