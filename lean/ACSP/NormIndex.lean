import ACSP.NumberFieldSelmer
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Counting the independent local tests for a quadratic norm -/
namespace ACSP.QuadraticForms
noncomputable section

variable {A B I : Type} [Group A] [Group B]

private theorem image_order (f : A →* B) :
    Nat.card f.range * Nat.card f.ker = Nat.card A := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker).symm

variable [Finite A] [Finite B]

/-- On square classes, extension kills at least the defining class of
the quadratic extension. Every class with square norm comes from below. -/
theorem norm_index (j : A →* B) (n : B →* A) (killed : ∃ a, a ≠ 1 ∧ j a = 1)
    (descend : n.ker ≤ j.range) :
    Nat.card (A ⧸ n.range) * (2 * Nat.card B) ≤ Nat.card A ^ 2 := by
  obtain ⟨a,ha,h⟩ := killed
  have : Nontrivial j.ker :=
    ⟨⟨⟨a,h⟩,1,fun e => ha (congrArg Subtype.val e)⟩⟩
  have bound : Nat.card n.ker * 2 ≤ Nat.card A := by
    rw [← image_order j]
    exact Nat.mul_le_mul (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective descend))
      (show 2 ≤ Nat.card j.ker from Finite.one_lt_card)
  calc
    _ = (Nat.card (A ⧸ n.range) * Nat.card n.range) * (Nat.card n.ker * 2) := by
      rw [← image_order n]
      ring
    _ ≤ _ := by
      rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup n.range,sq]
      exact Nat.mul_le_mul_left _ bound

/-- It suffices to realize every pattern of passing and failing the local tests.
There is no hypothesis on the indices of the local norm groups. -/
theorem norm_of_tests [Finite I] (j : A →* B) (n : B →* A)
    (killed : ∃ a, a ≠ 1 ∧ j a = 1) (descend : n.ker ≤ j.range)
    (size : Nat.card A ^ 2 ≤ 2 ^ Nat.card I * (2 * Nat.card B))
    (H : I → Subgroup A) (necessary : ∀ i, n.range ≤ H i)
    (realize : ∀ S : Set I, ∃ a : A, ∀ i, a ∈ H i ↔ i ∈ S)
    {x : A} (pass : ∀ i, x ∈ H i) : x ∈ n.range := by
  classical
  let test : A ⧸ n.range → Set I := Quotient.lift (fun a => {i | a ∈ H i}) (by
    intro a b hab
    ext i
    have mem := necessary i (QuotientGroup.leftRel_apply.mp hab)
    change a ∈ H i ↔ b ∈ H i
    simpa only [mul_inv_cancel_left] using ((H i).mul_mem_cancel_right (y := a) mem).symm)
  have onto : Function.Surjective test := by
    intro S
    obtain ⟨a,ha⟩ := realize S
    exact ⟨QuotientGroup.mk a,Set.ext ha⟩
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (A ⧸ n.range)
  have le : Nat.card (A ⧸ n.range) ≤ Nat.card (Set I) := by
    rw [Nat.card_eq_fintype_card (α := Set I),Fintype.card_set,← Nat.card_eq_fintype_card]
    exact Nat.le_of_mul_le_mul_right ((norm_index j n killed descend).trans size)
      (Nat.mul_pos (by decide) Nat.card_pos)
  have eq := le.antisymm (Nat.card_le_card_of_surjective test onto)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  have inj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq eq)).mpr onto
  have eqTest : test (QuotientGroup.mk (1 : A)) = test (QuotientGroup.mk x) :=
    Set.ext fun i => iff_of_true ((H i).one_mem) (pass i)
  simpa only [inv_one,one_mul] using QuotientGroup.eq.mp (inj eqTest)

end
end ACSP.QuadraticForms

