import ACSP.HurwitzRestrictionRanks

/-! # An integral lift with prescribed linear reduction

Each word and compatible linear residue specify exactly one integral
matrix. The two possible lifts of the word are distinguished by their
opposite reductions.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

structure LinearLift (R : Reduction N G) (C : CentralQuotient F G) where
  q : Linear →* H
  r : Linear →* GroupSp (Fin 3) F
  comm : ∀ x, R.p (q x) = C.π (r x)
  onto : ∀ w s, R.p w = C.π s → ∃ x, q x = w ∧ r x = s
  faithful : ∀ x, q x = 1 → r x = 1 → x = 1

theorem lift_words_onto (cover : HoroballCover) : Function.Surjective (liftWords cover) := by
  intro w
  obtain ⟨x,h⟩ := project_onto (wordMap w)
  exact ⟨x,(word_bijective cover).1 ((recover_linear cover x).trans h)⟩

theorem lift_words_one (cover : HoroballCover) (x : Linear) :
    liftWords cover x = 1 ↔ mat x = 1 ∨ mat x = -1 := by
  rw [← project_eq_one,← recover_linear cover,← map_one wordMap]
  exact (word_bijective cover).1.eq_iff.symm

omit [Fintype F] in
theorem minus_distinct (two : (2:F) ≠ 0) :
    (negation : GroupSp (Fin 3) F) ≠ 1 := by
  intro h
  have e := negation_val.symm.trans (congrArg Subtype.val h)
  have m : -(1:F) = 1 := by
    let i : Fin 3 ⊕ Fin 3 := Sum.inl 0
    have v := congrArg (fun a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F => a i i) e
    change (-1 : Matrix _ _ F) i i = (1 : Matrix _ _ F) i i at v
    simpa using v
  exact two (by simpa [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp m)

omit [Fintype F] in
theorem opposite_residue (S : Splitting F) {x : Linear} (hx : mat x = -1) :
    S.six x = -1 := by
  have e : integralPart x = -1 := by
    apply integral_unique
    rw [forget_integralPart,hx,map_neg,map_one]
  change S.matrixMap (integralPart x) = -1
  rw [e,map_neg,map_one]


end
end ACSP.Hurwitz.Arithmetic
