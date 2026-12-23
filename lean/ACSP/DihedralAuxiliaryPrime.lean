import ACSP.DihedralBundleMatrix
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # A prime p = 1 + 4n with −n nonsquare at the ramified prime -/
namespace ACSP.Arithmetic.Dihedral
variable (r : ℕ) [Fact r.Prime] [Fact (2 < r)]

theorem auxiliary_prime (bound : ℕ) :
    ∃ p n : ℕ, bound < p ∧ 3 < p ∧ r < p ∧ p.Prime ∧
      0 < n ∧ p = 1 + 4*n ∧ ¬ IsSquare (1 - (p : ZMod r)) ∧ ¬ IsSquare (-(n : ZMod r)) := by
  have pr : Nat.Prime r := Fact.out
  have gt : 2 < r := Fact.out
  have co : Nat.Coprime 4 r :=
    (Nat.coprime_two_left.mpr (pr.odd_of_ne_two (by omega))).pow_left 2
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by
    rw [ringChar.eq (ZMod r) r]
    omega)
  obtain ⟨a,h4,hr⟩ := Nat.chineseRemainder co 1 (1-b).val
  have eq : (a : ZMod r) = 1-b := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hr).trans
    (ZMod.natCast_zmod_val _)
  have ca : Nat.Coprime a 4 := by
    have h : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun e => (by decide : ¬ 2 ∣ 1) ((h4.dvd_iff (by decide : 2 ∣ 4)).mp e))
    exact (h.pow_left 2).symm
  have cr : Nat.Coprime a r := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dvd
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    rw [eq,sub_eq_zero] at e
    exact hb ⟨1,by rw [← e,one_mul]⟩
  obtain ⟨p,large,hp,ha⟩ := Nat.forall_exists_prime_gt_and_modEq (bound+r+3)
    (by positivity : 4*r ≠ 0) (ca.mul_right cr)
  have mod4 := (ha.of_dvd (dvd_mul_right 4 r)).trans h4
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp mod4.symm
  have ps : p = 1+4*n := by omega
  have ns : ¬ IsSquare (1 - (p : ZMod r)) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.of_dvd (dvd_mul_left r 4)),
      eq,sub_sub_cancel]
    exact hb
  refine ⟨p,n,by omega,by omega,by omega,hp,by omega,ps,ns,?_⟩
  rintro ⟨x,hx⟩
  apply ns
  refine ⟨2*x,?_⟩
  rw [ps,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  push_cast
  linear_combination 4 * hx

end ACSP.Arithmetic.Dihedral
