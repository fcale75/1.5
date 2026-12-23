import ACSP.HurwitzFourthPower

/-!
# Projecting all columns of the extension

The last four bits disappear upon passage to even functions.
The remaining contribution is exactly the small column, or
zero on the last four input vectors.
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


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

variable (b : ℕ → Extra K k)

def smallRead (a : ℕ) : Y K k :=
  ∑ i ∈ Finset.range 252, if a.testBit i then projectEven (b i) else 0

omit [N.Normal] in
theorem decode_small (a : ℕ) : smallRead b a =
    Formula.decode (V := evenTwist R C D root) 5 (fun i => projectEven (b i)) a := rfl

theorem truncate_high (kill : ∀ i < 256, 252 ≤ i → projectEven (b i) = 0)
    (x y : ℕ) :
    projectEven (∑ i ∈ Finset.range 256, if (x ^^^ (y <<< 252)).testBit i then b i else 0) =
      smallRead b x := by
  rw [map_sum,smallRead]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by decide : 252 ≤ 256))
  · intro i hi
    obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hi
    split
    · exact kill i (Finset.mem_range.mp h) (by simpa using n)
    exact map_zero _
  intro i hi
  have lt := Finset.mem_range.mp hi
  have low (x y : ℕ) : (x ^^^ (y <<< 252)).testBit i = x.testBit i := by
    simp [Nat.testBit_shiftLeft,not_le.mpr lt]
  rw [low]
  split
  · rfl
  exact (map_zero _).symm

theorem project_read (kill : ∀ i < 256, 252 ≤ i → projectEven (b i) = 0)
    (g : Gen) (j : ℕ) :
    projectEven (readColumn b g j) =
      smallRead b (if j < 252 then Formula.column 5 g j else 0) :=
  truncate_high b kill _ (product16 (extraEntry g (j/4)) (2^(j%4)))

def ProjectedColumns : Prop :=
  ∀ (g : Gen) i, i < 252 →
    (evenTwist R C D root).ρ (PresentedGroup.of g) (projectEven (b i)) =
      Formula.decode (V := evenTwist R C D root) 5 (fun j => projectEven (b j))
        (Formula.column 5 g i)

omit [N.Normal] in
theorem projected_action (kill : ∀ i < 256, 252 ≤ i → projectEven (b i) = 0)
    (cols : ProjectedColumns R C D root b) (g : Gen) (j : ℕ) (hj : j < 256) :
    (evenTwist R C D root).ρ (PresentedGroup.of g) (projectEven (b j)) =
      projectEven (readColumn b g j) := by
  rw [project_read b kill,decode_small R C D root]
  split
  · exact cols g j ‹_›
  rename_i ge
  rw [kill j hj (not_lt.mp ge)]
  change (evenTwist R C D root).ρ (PresentedGroup.of g) 0 = _
  rw [map_zero]
  simp [Formula.decode]


end
end ACSP.Hurwitz.FiniteModel
