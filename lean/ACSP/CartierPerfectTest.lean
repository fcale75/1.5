import ACSP.CartierCharacterValues

/-! # Cartier duality separates points over all test algebras -/
namespace ACSP.Inversion.Cartier
open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- Test equality on the universal point of the second factor after
extending S to S ⊗ R. Surjectivity on the dual coordinate ring suffices. -/
theorem distinct_of_surjective {z : R ⊗[k] R} (h : Function.Surjective (transposeMap z)) :
    distinctCharacters z := by
  intro S _ _ x y same
  have eq : character z x = character z y :=
    same (S ⊗[k] R) includeLeft includeRight
  ext a
  obtain ⟨f,hf⟩ := h a
  change second f z = a at hf
  rw [← hf,← coefficient z x f,← coefficient z y f,eq]

end
end ACSP.Inversion.Cartier
