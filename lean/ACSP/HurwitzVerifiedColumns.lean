import ACSP.HurwitzPackedMass

/-! # The integer matrices follow from the symplectic lifts -/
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


omit [N.Normal] in
theorem verified_three (psi : (D.ψ 1 : k) = t)
    (g : Gen → GroupSp (Fin 3) K) (mat : ∀ w, MatchesTransform w (g w))
    (lift : ∀ w, R.p (PresentedGroup.of w) = C.π (g w)) : ThreeColumns R C D root := by
  have poly : t^2 = 1+t := by
    have h : t^2 + (1+t) = 0 := by rw [add_comm 1,← add_assoc,root]
    exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero (1+t)).symm)
  apply columns_of_entries R C D root (p := 3) (n := 14) (d := 2) (by decide) (by decide)
    (rankThree C) t atThree atThree_zero three_labels (bitsThree t)
    (orbit_sites t atThree 14 2 three_labels) g lift
  intro w i hi j hj
  exact packed_column (.inl rfl) D t poly (psi.trans (pow_one t).symm)
    (pow_one t).symm (mat w) i hi j hj

theorem five_signs (i : ℕ) (hi : i < 63) (j : ℕ) (hj : j < 63) :
    (atFive j = atFive i ∨ atFive j = -atFive i) ↔ i = j := by
  constructor
  · rintro (eq|eq)
    · exact five_labels.distinct i hi j hj eq.symm
    by_cases h : i = 0
    · rw [h,five_labels.zero,neg_zero] at eq
      exact five_labels.distinct i hi j hj (by rw [eq,h,five_labels.zero])
    exact (five_labels.signs j hj i hi h eq).elim
  rintro rfl
  exact .inl rfl

omit [N.Normal] in
theorem verified_five (C₅ : CentralQuotient (ZMod 5) G) (D₅ : Formulas (ZMod 5) k)
    (a : k) (poly : a^4 = 1+a) (tw : t = a^5) (psi : (D₅.ψ 1 : k) = a^3)
    (g : Gen → GroupSp (Fin 3) (ZMod 5)) (mat : ∀ w, MatchesTransform w (g w))
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₅.π (g w)) :
    ProjectedColumns R C₅ D₅ root (bitsFive a atFive) := by
  apply columns_of_entries R C₅ D₅ root (p := 5) (n := 63) (d := 4) (by decide) (by decide)
    (rankFive C₅) a atFive five_labels.zero five_signs (fun i => projectEven (bitsFive a atFive i))
    (projected_site a atFive five_labels) g lift
  intro w i hi j hj
  have site (m : ℕ) (hm : m < 63) :
      atFive m = vectorOfPoint 5 (Formula.point 5 m) := by rw [atFive,Nat.mod_eq_of_lt hm]
  dsimp only
  rw [site j hj,site (i/4) (by omega)]
  exact packed_column (.inr rfl) D₅ a poly psi tw (mat w) i hi j hj

end
end ACSP.Hurwitz.FiniteModel
