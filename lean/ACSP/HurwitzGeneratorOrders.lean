import ACSP.HurwitzResidue
import Mathlib.GroupTheory.OrderOfElement

/-!
# Commutation with the rotation group and exact orders

The generator c is a power of B. It also commutes with the factor of
B in the cusp, so it commutes with inversion. For the lower bounds on
orders use the small quotient of the abstract presentation.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

theorem Thirteen.commutes (x : Thirteen G) (hx : x.Valid) :
    Commute x.w x.i ∧ Commute x.w x.r ∧ Commute x.w x.u ∧ Commute x.w x.c := by
  obtain ⟨_,wd,hb,_,_,_,_,h⟩ := x.decompose.mp hx
  have rc : Commute x.r x.c := (Thirteen.bracket_comm _ _).mp
    (h _ (List.getElem_mem (show 8 < x.short.length from by change 8 < 68; decide)))
  have tc : Commute x.t x.c := (conjugates_iff.mp (x.cycle h).1).symm
  have bc : Commute x.b x.c := by
    have e := ((Commute.refl x.b).pow_right 3).inv_right
    rwa [hb,inv_inv] at e
  have wc : Commute x.w x.c := by
    have e := bc.mul_left (tc.mul_left (rc.pow_left 2)).inv_left
    rw [show x.b * (x.t * x.r ^ 2)⁻¹ = x.w by rw [Thirteen.b]; group] at e
    exact e
  obtain ⟨_,hi,hr,hu⟩ := x.rotations h
  rw [← hi,← hr,← hu]
  refine ⟨?_,?_,?_,wc⟩
  · exact (((((wd.inv_right.mul_right wc.inv_right).mul_right wd).mul_right
      wc.inv_right).mul_right wd).mul_right wc.inv_right).mul_right wd.inv_right
  · exact (((wd.inv_right.mul_right wc).mul_right wd).mul_right wc).mul_right wd.inv_right
  · exact ((wd.mul_right wc.inv_right).mul_right wd.inv_right).mul_right wc

namespace Residue

def action : H →* P :=
  (PresentedGroup.toGroup (model.descend check)).comp Thirteen.restore

theorem action_a : action A = model.a := by
  rw [action,MonoidHom.comp_apply,Thirteen.restore_a]
  simp only [Thirteen.a,Thirteen.d,Thirteen.gens,Thirteen.read,map_mul,map_inv,
    PresentedGroup.toGroup.of]
  rfl

theorem action_b : action B = model.b := by
  rw [action,MonoidHom.comp_apply,Thirteen.restore_b]
  simp only [Thirteen.b,Thirteen.gens,Thirteen.read,map_mul,map_pow,
    PresentedGroup.toGroup.of]
  rfl

theorem nontrivial : A ^ 2 ≠ 1 ∧ A ^ 3 ≠ 1 ∧ B ^ 3 ≠ 1 := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have h := congrArg action e
    rw [map_pow,action_a,map_one] at h
    exact (by decide +kernel : (model.a ^ 2) 0 ≠ (0 : Fin 27)) (congrArg (fun g : P => g 0) h)
  · have h := congrArg action e
    rw [map_pow,action_a,map_one] at h
    exact (by decide +kernel : (model.a ^ 3) 0 ≠ (0 : Fin 27)) (congrArg (fun g : P => g 0) h)
  · have h := congrArg action e
    rw [map_pow,action_b,map_one] at h
    exact (by decide +kernel : (model.b ^ 3) 0 ≠ (0 : Fin 27)) (congrArg (fun g : P => g 0) h)

end Residue

theorem generator_orders : orderOf A = 6 ∧ orderOf B = 9 := by
  have six := ((Thirteen.split_pair A B).mp holds).1
  have nine : (B⁻¹ ^ 3) ^ 3 = 1 :=
    holds _ (List.getElem_mem (show 7 < (relations A B).length by rw [length]; decide))
  rw [← pow_mul,inv_pow,inv_eq_one] at nine
  obtain ⟨a2,a3,b3⟩ := Residue.nontrivial
  constructor
  · refine orderOf_eq_of_pow_and_pow_div_prime (by decide) six ?_
    intro p hp hd
    rcases (hp.dvd_mul.mp (show p ∣ 2*3 from hd)) with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp h with e | rfl
      · exact (hp.ne_one e).elim
      exact a3
    · rcases (Nat.dvd_prime Nat.prime_three).mp h with e | rfl
      · exact (hp.ne_one e).elim
      exact a2
  · exact orderOf_eq_prime_pow (p := 3) (n := 1) (by simpa using b3) nine

end
end ACSP.Hurwitz.Words
