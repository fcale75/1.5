import ACSP.HurwitzEvenSubmodules

/-!
# Duality for the first two odd primes

At three the two opposite characters are exchanged. At five
rescaling by two identifies each simple representation with its dual.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Inflation
variable (C : CentralQuotient F G) (D E : Formulas F k)

abbrev Generated := Generates (simpleAction C D) (originClass C D)

omit [CharP k 2] in
theorem reverse (opp : ∀ a, D.ψ a = E.ψ (-a)) (a : F) : E.ψ a = D.ψ (-a) := by
  rw [opp,neg_neg]

def oppositeModels [DecidableEq F] (opp : ∀ a, D.ψ a = E.ψ (-a))
    (d : Generated C D) (e : Generated C E) :
    Models (simpleAction C D) (simpleAction C E) (evenAction C D) (evenAction C E) where
  first := .inr (essential C D E 1 one_ne_zero (by simpa using opp))
  second := .inl (essential C E D 1 one_ne_zero (by simpa using reverse D E opp))
  left := evenData C D d
  right := evenData C E e

def squareModels [DecidableEq F] (c : F) (sq : c^2 = -1)
    (d : Generated C D) (e : Generated C E) :
    Models (simpleAction C D) (simpleAction C E) (evenAction C D) (evenAction C E) := by
  have nc : c ≠ 0 := by
    intro h
    simp [h] at sq
  exact ⟨.inl (essential C D D c nc (by simp [sq])),
    .inr (essential C E E c nc (by simp [sq])),evenData C D d,evenData C E e⟩

scoped instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def modelsFive (C : CentralQuotient (ZMod 5) G) (D E : Formulas (ZMod 5) k)
    (d : Generated C D) (e : Generated C E) :
    Models (simpleAction C D) (simpleAction C E) (evenAction C D) (evenAction C E) :=
  squareModels C D E 2 (by decide) d e

theorem rankThree (C : CentralQuotient (ZMod 3) G) :
    finrank k (Y (ZMod 3) k) = 14 := by
  have h := size (k := k) C
  rw [ZMod.card] at h
  omega

theorem rankFive (C : CentralQuotient (ZMod 5) G) :
    finrank k (Y (ZMod 5) k) = 63 := by
  have h := size (k := k) C
  rw [ZMod.card] at h
  omega


end
end ACSP.Hurwitz.FiniteModel
