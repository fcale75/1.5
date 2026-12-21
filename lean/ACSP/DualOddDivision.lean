import ACSP.DualTateTest

/-! # Cancelling an odd divisor of the denominator of the rational homomorphism -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X Y H V : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup V] {B : TatePower F I k J}

namespace DualMaps
variable {q : TateQuotient B X} {D : DualMaps F I k X Y H V}
    {u : ∀ v : OddPlace F, (ringAt v)ˣ} {n : ℕ} {f : H}


theorem OnLattices.divide {p m : ℕ} (hp : p ≠ 0)
    (h : D.OnLattices q u (p*m) (p • f)) : D.OnLattices q u m f := by
  have eval (v : OddPlace F) (x : Vec I (FieldAt v)) :
      D.ev (p • f) (q.component v x) = D.ev f (q.component v (p • x)) := by
    rw [map_nsmul,AddMonoidHom.nsmul_apply,map_nsmul,map_nsmul]
  have surj (v : OddPlace F) (x : Vec I (FieldAt v)) : ∃ z, p • z = x := by
    refine ⟨(p : FieldAt v)⁻¹ • x,?_⟩
    rw [← Nat.cast_smul_eq_nsmul (FieldAt v),smul_inv_smul₀ (Nat.cast_ne_zero.mpr hp)]
  constructor
  · intro v x y
    obtain ⟨z,rfl⟩ := surj v x
    rw [← eval,h.at_place,mul_comm p m,mul_smul]
  intro v w ne x y
  obtain ⟨z,rfl⟩ := surj v x
  rw [← eval,h.away v w ne]

variable [IsAddTorsionFree V]

theorem cancel_odd {A : V} {m : ℕ} (odd : Odd m)
    (mat : D.matrix f = (m*n) • A) (test : D.OnLattices q u (m*n) f) :
    ∃ g, D.matrix g = n • A ∧ D.OnLattices q u n g := by
  induction m using Nat.recOnMul generalizing n f with
  | zero => exact (Nat.not_odd_zero odd).elim
  | one =>
    rw [one_mul] at mat test
    exact ⟨f,mat,test⟩
  | prime p hp =>
    obtain ⟨g,rfl⟩ := D.factor p hp odd f (test.kills odd (dvd_mul_right p n))
    rw [map_nsmul,mul_smul] at mat
    exact ⟨g,nsmul_right_injective hp.ne_zero mat,test.divide hp.ne_zero⟩
  | mul a b ha hb =>
    rw [mul_assoc] at mat test
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    obtain ⟨g,mg,tg⟩ := ha oa mat test
    exact hb ob mg tg

theorem clear_odd {A : V} (nz : n ≠ 0)
    (mat : D.matrix f = n • A) (test : D.OnLattices q u n f) :
    ∃ (c : ℕ) (g : H), D.matrix g = (2^c : ℕ) • A ∧ D.OnLattices q u (2^c) g := by
  obtain ⟨c,m,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 2 (by decide)
  rw [mul_comm] at mat test
  exact ⟨c,cancel_odd (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])) mat test⟩

end DualMaps
end
end ACSP.Arithmetic.HamiltonSplit
