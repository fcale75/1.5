import ACSP.LocalEmbedding
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A completely split rational prime

Embed the normal closure in the local field. This splits every
minimal polynomial over that field, including those of subfields.
-/
namespace ACSP.Auxiliary
open IntermediateField Polynomial

variable (E : Type*) [Field E] [NumberField E]

def SplitAt (t : ℕ) [Fact t.Prime] : Prop :=
  ∀ x : E, ((minpoly ℚ x).map (algebraMap ℚ ℚ_[t])).Splits

theorem split_prime (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ SplitAt E t := by
  let L := normalClosure ℚ E (AlgebraicClosure ℚ)
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let _ : IsNormalClosure ℚ E L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  obtain ⟨t,hp,large,⟨ι⟩⟩ := large_embedding L n
  refine ⟨t,hp,large,fun x => ?_⟩
  have s := (IsNormalClosure.splits (F := ℚ) (L := L) x).map ι.toRingHom
  rwa [Polynomial.map_map,show ι.toRingHom.comp (algebraMap ℚ L) = _ from ι.comp_algebraMap] at s

variable {E} {t : ℕ} [Fact t.Prime]

theorem SplitAt.subfield (s : SplitAt E t) {F : Type*} [Field F] [NumberField F]
    (ι : F →ₐ[ℚ] E) : SplitAt F t := by
  intro x
  rw [← minpoly.algHom_eq ι ι.injective x]
  exact s (ι x)

theorem SplitAt.count (s : SplitAt E t) :
    Fintype.card (E →ₐ[ℚ] ℚ_[t]) = Module.finrank ℚ E :=
  AlgHom.card_of_splits ℚ E ℚ_[t] s

end ACSP.Auxiliary
