import ACSP.WeilIsometry
import ACSP.PadicComplexIso

/-! # Changing the order of the translation and character coordinates

The complex model orders a phase vector as (translation, character).
ACSP uses (character, translation). The interchange negates the
alternating form and conjugates one symplectic group to the other.
-/
namespace ACSP.Sp.Parameter.ClassicalModel
open Matrix Weil
noncomputable section

variable {I J' P : Type} [Fintype I] [DecidableEq I] [Fintype J'] [DecidableEq J']
    [Field P] (e : I ≃ J')

def switch : I ⊕ I ≃ J' ⊕ J' :=
  (Equiv.sumComm I I).trans (e.sumCongr e)

omit [Fintype I] [Fintype J'] in
theorem switch_form :
    (J J' P).submatrix (switch e) (switch e) = -J I P := by
  ext (i|i) (j|j) <;> simp [J, switch, Matrix.one_apply]

def change : GroupSp J' P →* GroupSp I P where
  toFun g := ⟨g.val.submatrix (switch e) (switch e), by
    have h : g.val * J J' P * g.valᵀ = J J' P := g.property
    change _ * J I P * _ = J I P
    apply neg_injective
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, ← switch_form e,
      transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]⟩
  map_one' := Subtype.ext (submatrix_one_equiv _)
  map_mul' x y := Subtype.ext (submatrix_mul_equiv x.val y.val (switch e) (switch e) (switch e)).symm

theorem change_onto : Function.Surjective (change (P := P) e) := by
  intro g
  refine ⟨change e.symm g, ?_⟩
  apply Subtype.ext
  change (g.val.submatrix (switch e.symm) (switch e.symm)).submatrix (switch e) (switch e) = _
  ext (i|i) (j|j) <;> simp [switch]

def phase (v : Vec I P) : Vec J' P := v ∘ (switch e).symm

theorem phase_action (g : GroupSp J' P) (v : Vec I P) :
    phase e (act (change e g) v) = act g (phase e v) := by
  change ((g.val.submatrix (switch e) (switch e)) *ᵥ v) ∘ (switch e).symm = _
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm]
  rfl

end
end ACSP.Sp.Parameter.ClassicalModel
