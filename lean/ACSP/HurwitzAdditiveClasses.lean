import ACSP.HurwitzLocalCoordinate

/-! # The two square classes of character at three and five -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]
variable {p : ℕ} [Fact p.Prime]

omit [CharP k 2] in
theorem character_multiple (D E : Formulas (ZMod p) k) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∀ b, E.ψ (a*b) = D.ψ b := by
  have prim : IsPrimitiveRoot (E.ψ 1 : k) p :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime_iff.mpr (prime_value E))
  obtain ⟨i,_,hi⟩ := prim.eq_pow_of_pow_eq_one (prime_value D).1
  have eq : E.ψ i = D.ψ 1 := Units.ext ((psi_nat E i).trans hi)
  refine ⟨i,?_,?_⟩
  · intro z
    rw [z,E.at_zero] at eq
    exact (prime_value D).2 ((congrArg Units.val eq.symm).trans Units.val_one)
  intro b
  apply Units.ext
  rw [← ZMod.natCast_zmod_val b,← Nat.cast_mul,psi_nat,psi_nat,pow_mul,hi]

def TwoClasses (p : ℕ) : Prop :=
  ∀ a : ZMod p, a ≠ 0 → ∃ s : ZMod p, s ≠ 0 ∧ (s^2 = a ∨ s^2 = 2*a)

theorem classes_three : TwoClasses 3 := by unfold TwoClasses; decide +kernel
theorem classes_five : TwoClasses 5 := by unfold TwoClasses; decide +kernel

theorem character_class [PerfectRing k 2] (classes : TwoClasses p)
    (D E : Formulas (ZMod p) k) :
    ∃ s : ZMod p, s ≠ 0 ∧
      ((∀ b, E.ψ (s^2*b) = D.ψ b) ∨ (∀ b, E.ψ (s^2*b) = (other D).ψ b)) := by
  obtain ⟨a,ha,h⟩ := character_multiple D E
  obtain ⟨s,hs,r⟩ := classes a ha
  refine ⟨s,hs,?_⟩
  rcases r with e|e
  · left; rwa [e]
  right
  intro b
  rw [e,mul_assoc,two_mul,E.add,h]
  apply Units.ext
  rw [Units.val_mul,← pow_two,conjugate_other D b]

end
end ACSP.Hurwitz.FiniteModel
