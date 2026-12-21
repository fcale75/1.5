import ACSP.SimTorus
import ACSP.LiftResidueSquare
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # Two nonsquares adding up to one in the prime field -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nonsquare_pair (hp : p ≠ 2) :
    ∃ a : ZMod p, ¬IsSquare a ∧ ¬IsSquare (1-a) := by
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ringChar.eq (ZMod p) p]; exact hp)
  by_contra! h
  have sq (n : ℕ) : IsSquare (n : ZMod p) := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact IsSquare.zero
    | succ n ih =>
      rw [Nat.cast_succ]
      let a := (n : ZMod p) + 1
      change IsSquare a
      by_contra ns
      have na : a ≠ 0 := fun e => ns (e ▸ IsSquare.zero)
      have nn : (n : ZMod p) ≠ 0 := by
        intro e
        apply ns
        rw [show a = 1 by simp [a,e]]
        exact IsSquare.one
      have inv : ¬IsSquare a⁻¹ := fun t => ns (by simpa using t.inv)
      have d : 1 - a⁻¹ = (n:ZMod p) / a := by
        field_simp
        exact add_sub_cancel_right _ _
      have t := h _ inv
      rw [d] at t
      exact ns (by simpa [div_div_eq_mul_div,nn] using ih.div t)
  exact hu (by simpa using sq u.val)

theorem residue_square_lift (hp : p ≠ 2) (a : ℤ_[p]ˣ)
    (sq : IsSquare (PadicInt.toZMod a.val)) : IsSquare (units p a) := by
  have two : IsUnit (2 : ℤ_[p]) := residue_unit _ (by
    rw [map_ofNat]
    intro e
    have d := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using e)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp d))
  have sr : IsSquare (residue ℤ_[p] a.val) := by
    rw [PadicInt.toZMod_eq_residueField_comp_residue,RingHom.comp_apply] at sq
    simpa using sq.map PadicInt.residueField.symm
  let _ : IsLocalRing (PadicInt.subring p) := inferInstanceAs (IsLocalRing ℤ_[p])
  let _ : CompactSpace (PadicInt.subring p) := PadicInt.compactSpace p
  have f : IsSquare (units p a).val := Balls.lift_square (O := PadicInt.subring p)
    (fun _ => PadicInt.mem_subring_iff p) two a.isUnit sr
  obtain ⟨b,hb⟩ := f
  have nz : b ≠ 0 := fun e => (units p a).ne_zero (by rw [hb,e,zero_mul])
  exact ⟨Units.mk0 b nz,Units.ext hb⟩

end
end ACSP.Sp.RankOne

