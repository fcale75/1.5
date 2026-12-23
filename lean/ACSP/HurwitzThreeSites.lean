import ACSP.HurwitzFiveFromFirst

/-! # At three take the masses of the fourteen sign orbits -/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 3
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)


def orbitBits [DecidableEq F] (a : k) (x : ℕ → Space F) (d i : ℕ) : Y F k :=
  ⟨fun y => if y = x (i/d) ∨ y = -x (i/d) then a^(i%d) else 0,by
    apply (even_iff _).mpr
    intro y
    simp only [neg_eq_iff_eq_neg,neg_neg,or_comm]⟩

omit [Fintype F] in
theorem orbit_sites [DecidableEq F] (a : k) (x : ℕ → Space F) (n d : ℕ)
    (labels : ∀ i < n, ∀ j < n, (x j = x i ∨ x j = -x i) ↔ i = j) :
    PowerSites a x (orbitBits a x d) n d := by
  intro j hj i hi
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
  have le := (Nat.div_lt_iff_lt_mul hd).mpr hi
  simp only [orbitBits,labels _ le j hj]

def atThree (i : ℕ) : Space K := vectorOfPoint 3 (Formula.point 3 i)

theorem atThree_zero : atThree 0 = 0 := by
  funext j
  fin_cases j <;> decide

set_option maxHeartbeats 3000000 in
theorem three_labels (i : ℕ) (hi : i < 14) (j : ℕ) (hj : j < 14) :
    (atThree j = atThree i ∨ atThree j = -atThree i) ↔ i = j := by
  have chk : ∀ l m : Fin 14,
      (atThree m.val = atThree l.val ∨ atThree m.val = -atThree l.val) ↔
        l.val = m.val := by decide +kernel
  exact chk ⟨i,hi⟩ ⟨j,hj⟩

abbrev bitsThree (a : k) := orbitBits a atThree 2

end
end ACSP.Hurwitz.FiniteModel
