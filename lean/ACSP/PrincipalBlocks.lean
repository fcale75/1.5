import ACSP.RefineCharacter

/-!
# Independent matrix factors in the principal group

The scalar multiplier is allowed to range over a separate subgroup.
The principal condition on each matrix is written using its integral
coordinate X in 1+bX. The only lifting used is the inclusion of the
product of integral general linear groups.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {G B F I J : Type*} [Group G] [CommGroup B] [Field F]
    [Fintype J] [DecidableEq J] {P : Subgroup G} {O : Subring F} {b : O}

def entry (b : O) (X : Matrix J J O) := O.subtype.mapMatrix (1 + b • X)

theorem entry_val (b : O) (X : Matrix J J O) :
    entry b X = 1 + b.val • O.subtype.mapMatrix X := by
  unfold entry
  rw [map_add,map_one]
  rfl

structure Blocks (P : Subgroup G) (b : O) (I J B : Type*) [Fintype J] [DecidableEq J]
    [CommGroup B] where
  matrix : I → G →* Matrix J J F
  scalar : G →* B
  separate : ∀ g h, scalar g = scalar h → (∀ i, matrix i g = matrix i h) → g = h
  scalars : Subgroup B
  mem : ∀ g, g ∈ P ↔ scalar g ∈ scalars ∧ ∀ i, ∃ X, matrix i g = entry b X
  lift : ∀ C : I → GL J O, ∃ g, scalar g = 1 ∧ ∀ i,
    matrix i g = O.subtype.mapMatrix (C i).val
  unit : ∀ X : Matrix J J O, IsUnit (1 + b • X)

namespace Blocks
variable (D : Blocks P b I J B)

theorem coords (z : P) (i : I) : ∃ X, D.matrix i z.val = entry b X :=
  ((D.mem _).mp z.property).2 i

theorem exists_block (i : I) (X : Matrix J J O) :
    ∃ z : P, D.scalar z.val = 1 ∧ D.matrix i z.val = entry b X ∧
      ∀ j, j ≠ i → D.matrix j z.val = 1 := by
  classical
  let A : I → Matrix J J O := fun j => if j = i then X else 0
  obtain ⟨g,sg,hg⟩ := D.lift (fun j => (D.unit (A j)).unit)
  have h (j) : D.matrix j g = entry b (A j) := by
    rw [hg,IsUnit.unit_spec]
    rfl
  have mem := (D.mem g).mpr ⟨by rw [sg]; exact D.scalars.one_mem,fun j => ⟨_,h j⟩⟩
  exact ⟨⟨g,mem⟩,sg,by simpa [A] using h i,fun j ne => by simpa [A,ne,entry] using h j⟩

noncomputable def block (i : I) (X : Matrix J J O) : P := (D.exists_block i X).choose

theorem scalar_block (i : I) (X : Matrix J J O) : D.scalar (D.block i X).val = 1 :=
  (D.exists_block i X).choose_spec.1

theorem at_block (i : I) (X : Matrix J J O) : D.matrix i (D.block i X).val = entry b X :=
  (D.exists_block i X).choose_spec.2.1

theorem off_block (i : I) (X : Matrix J J O) {j : I} (ne : j ≠ i) :
    D.matrix j (D.block i X).val = 1 :=
  (D.exists_block i X).choose_spec.2.2 j ne

theorem cancel (i : I) (x y : G) (eq : D.matrix i x = D.matrix i y) :
    D.matrix i (x⁻¹*y) = 1 := by
  rw [map_mul,← eq,← map_mul,inv_mul_cancel,map_one]

theorem other (i : I) (x y : G) (eq : D.matrix i x = 1) :
    D.matrix i (x⁻¹*y) = D.matrix i y := by
  have inv := D.cancel i x 1 (eq.trans (map_one _).symm)
  rw [mul_one] at inv
  rw [map_mul,inv,one_mul]

theorem by_blocks [Finite I] (f : P → Prop) (one : f 1)
    (mul : ∀ a c, f a → f c → f (a*c)) (z : P) (sz : D.scalar z.val = 1)
    (X : I → Matrix J J O) (eq : ∀ i, D.matrix i z.val = entry b (X i))
    (each : ∀ i, f (D.block i (X i))) : f z := by
  classical
  let _ := Fintype.ofFinite I
  suffices step : ∀ S : Finset I, ∀ y : P, D.scalar y.val = 1 →
      (∀ i ∈ S, D.matrix i y.val = entry b (X i)) →
      (∀ i ∉ S, D.matrix i y.val = 1) → f y by
    exact step Finset.univ z sz (fun i _ => eq i) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y sy _ hy
    have e : y = 1 := Subtype.ext (D.separate _ 1 (sy.trans (map_one _).symm)
      (fun i => (hy i (by simp)).trans (map_one _).symm))
    rwa [e]
  | @insert i S hi ih =>
    intro y sy onS offS
    let a := D.block i (X i)
    have h : f (a⁻¹ * y) := by
      apply ih
      · change D.scalar (a.val⁻¹ * y.val) = 1
        rw [map_mul,map_inv,sy,show D.scalar a.val = 1 from D.scalar_block _ _,inv_one,one_mul]
      · intro j hj
        have ne : j ≠ i := fun e => hi (e ▸ hj)
        exact (D.other _ _ _ (D.off_block _ _ ne)).trans (onS _ (Finset.mem_insert_of_mem hj))
      · intro j hj
        by_cases e : j = i
        · subst j
          exact D.cancel _ _ _ ((D.at_block i (X i)).trans (onS _ (Finset.mem_insert_self _ _)).symm)
        exact (D.other _ _ _ (D.off_block _ _ e)).trans (offS _ (by simp [e,hj]))
    simpa only [mul_inv_cancel_left] using mul a _ (each i) h

end Blocks
end ACSP.Picard
