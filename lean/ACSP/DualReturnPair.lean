import ACSP.DualReturnSum

/-! # The product pairing and the two composites of the isogenies -/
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

variable [IsAlgClosed k]

theorem return_forward (P : J → Points k) :
    q.isogeny.toPower (q.φ P) = q.isogeny.degree • P := by
  let n := q.isogeny.degree
  choose Q h using fun j => divide_odd q.isogeny.odd (P j)
  have eq : n • Q = P := funext h
  have z : q.isogeny.toPower (q.φ Q) - n • Q ∈ q.φ.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_nsmul]
    exact sub_eq_zero.mpr (q.isogeny.composite _)
  rw [q.ker] at z
  have t : n • (q.isogeny.toPower (q.φ Q) - n • Q) = 0 := B.bounds.choose_spec.killed z
  rw [smul_sub,← map_nsmul,← map_nsmul,eq] at t
  exact sub_eq_zero.mp t

variable [Fintype J] {p n : ℕ} [Fact p.Prime] (odd : Odd p)
    {P Q R : J → Points k}
local notation "L" => CurveSections.level (polynomialSections k p odd) n

theorem sumPair_add (h : p^n • P = 0) (a : p^n • Q = 0) (b : p^n • R = 0) :
    sumPair odd n P (Q+R) = sumPair odd n P Q + sumPair odd n P R := by
  unfold sumPair
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (L).add_right (congrFun h i) (congrFun a i) (congrFun b i)

theorem sumPair_zero (h : p^n • P = 0) : sumPair odd n P 0 = 0 := by
  have e := sumPair_add odd h (smul_zero _) (smul_zero _)
  rw [add_zero] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem sumPair_single [DecidableEq J] (h : p^n • P = 0) (i : J) (z : Points k) :
    sumPair odd n P (Pi.single i z) = (L).pair (P i) z := by
  rw [sumPair,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne]
    have e := (L).add_right (x := P j) (congrFun h j) (smul_zero _) (smul_zero _)
    rw [add_zero] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  · simp

theorem sumPair_switch (h : p^n • P = 0) (g : p^n • Q = 0) (r : ℕ) :
    sumPair odd n (r • P) Q = sumPair odd n P (r • Q) := by
  apply Finset.sum_congr rfl
  intro j _
  have x : p^n • P j = 0 := congrFun h j
  have y : p^n • Q j = 0 := congrFun g j
  have t : p^n • r • Q j = 0 := by rw [smul_comm,y,smul_zero]
  rw [Pi.smul_apply,Pi.smul_apply,(L).multiple x y,← neg_neg ((L).pair (P j) (r • Q j)),
    ← (L).skew x t,(L).multiple y x,(L).skew x y]
  have neg (z : Additive kˣ) : r • (-z) = -(r • z) := map_neg (r • AddMonoidHom.id _) z
  rw [neg,neg_neg]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
