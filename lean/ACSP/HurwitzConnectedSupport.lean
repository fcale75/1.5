import ACSP.HurwitzCoordinateSupport

/-!
# The support off the origin

Keeping one nonzero coordinate unchanged allows all other
coordinates to be changed. A second coordinate can then be
used to connect the given vector to the all-ones vector.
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


open Weil
variable (C : CentralQuotient F G) (D : Formulas F k)
    (U : Submodule k (Y F k)) (st : Stable (evenAction C D) U)

open Function

include st in
theorem anchored (i : Fin 3) (x y : Space F) (hi : x i ≠ 0) (e : x i = y i)
    (hx : Hits U x) : Hits U y := by
  suffices aux : ∀ s : Finset (Fin 3), i ∉ s → ∀ z : Space F, Hits U z →
      (∀ a ∉ s, z a = y a) → Hits U y by
    exact aux (Finset.univ.erase i) (by simp) x hx (by simpa using e)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ z hz he
    exact (show z = y by ext a; exact he a (by simp)) ▸ hz
  | @insert a s _ ih =>
    intro hn z hz he
    have ia : i ≠ a := fun h => hn (by simp [h])
    have nz : z i ≠ 0 := by rw [he i hn,← e]; exact hi
    apply ih (fun h => hn (Finset.mem_insert_of_mem h)) _
      (change_entry C D U st z hz i a nz ia (y a))
    intro b hb
    by_cases eq : b = a
    · simp [eq]
    rw [update_of_ne eq]
    exact he b (by simp [eq,hb])

include st in
theorem connect_one (x : Space F) (nx : x ≠ 0) : Hits U x ↔ Hits U 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  obtain ⟨j,hj⟩ := exists_ne i
  let y : Space F := update 1 i (x i)
  have ei : x i = y i := by simp [y]
  have ej : y j = (1 : Space F) j := update_of_ne hj _ _
  have ni : y i ≠ 0 := ei ▸ hi
  have nj : y j ≠ 0 := ej.symm ▸ one_ne_zero
  exact ⟨fun h => anchored C D U st j y 1 nj ej (anchored C D U st i x y hi ei h),
    fun h => anchored C D U st i y x ni ei.symm
      (anchored C D U st j 1 y one_ne_zero ej.symm h)⟩

include st in
theorem everywhere (ne : U ≠ ⊥) (x : Space F) (nx : x ≠ 0) : Hits U x := by
  apply (connect_one C D U st x nx).mpr
  obtain ⟨f,hf,nf⟩ := (Submodule.ne_bot_iff U).mp ne
  have nz : f.val ≠ 0 := fun e => nf (Subtype.ext e)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp nz
  have h : Hits U y := ⟨f,hf,hy⟩
  by_cases e : y = 0
  · subst y
    have n : update (0 : Space F) 0 1 ≠ 0 := by
      intro eq
      simpa using congrFun eq 0
    exact (connect_one C D U st _ n).mp (from_zero C D U st h 0 1)
  exact (connect_one C D U st y e).mp h


end
end ACSP.Hurwitz.FiniteModel
