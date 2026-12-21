import ACSP.InversionWitness

/-!
# Evaluating the two translates at the reflection

The inverse lift also acts on the first factor alone. Restricting
the two terms separately to the second factor gives the evaluations
at P and at -P, up to two nonzero factors. Separating these points
by a section makes the second term vanish.
-/
namespace ACSP.Inversion
noncomputable section
variable {k M Z A B Y : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup Y] [Module k Y]

/-- Pullbacks of both terms of the evaluation sequence. -/
structure Pull (D : Evaluation k M Z) (E : Evaluation k A B)
    (s : M →ₗ[k] M) (t : A →ₗ[k] A) where
  middle : M →ₗ[k] A
  classes : Z →ₗ[k] B
  base : ∀ b, middle (D.ι b) = E.ι b
  comm : ∀ w, middle (s w) = t (middle w)
  over : ∀ w, E.π (middle w) = classes (D.π w)

variable {D : Evaluation k M Z} {E : Evaluation k A B} {s : M →ₗ[k] M}
    {t : A →ₗ[k] A} {V : Cover k} {z : V.H}

structure Translates (D : Evaluation k M Z) (s : M →ₗ[k] M) (E : Evaluation k A B)
    (t : A →ₗ[k] A) (Y : Type) [AddCommGroup Y] [Module k Y]
    (L : V.Square) (z : V.H) where
  five : Pull L.seq E V.onIdeal t
  includeFactor : Pull D E s t
  rigid : ∀ b, t (E.ι b) = E.ι b
  atP : Y →ₗ[k] k
  atNegP : Y →ₗ[k] k
  separate : ¬ atNegP.ker ≤ atP.ker
  plus : Y →ₗ[k] Z
  minus : Y →ₗ[k] Z
  c : kˣ
  d : kˣ
  positive : ∀ y, includeFactor.classes (plus y) =
    (c.val * atP y) • five.classes z
  negative : ∀ y, includeFactor.classes (minus y) =
    (d.val * atNegP y) • five.classes z
  fixed : ∀ y w, D.π w = plus y + minus y → D.π (s w) = plus y + minus y

namespace Translates
variable {L : V.Square}

theorem detect (H : Translates D s E t Y L z) (value : L.seq.Value V.onIdeal z 1) :
    ∃ y a, H.atNegP y = 0 ∧ H.atP y ≠ 0 ∧ a ≠ 0 ∧ D.Value s (H.plus y + H.minus y) a := by
  obtain ⟨y,neg,pos⟩ := Set.not_subset.mp H.separate
  have zero : H.atNegP y = 0 := neg
  have nz : H.atP y ≠ 0 := pos
  refine ⟨y,H.c.val * H.atP y,zero,nz,mul_ne_zero H.c.ne_zero nz,?_⟩
  apply Evaluation.Value.of_pullback H.includeFactor.middle H.includeFactor.classes
    H.includeFactor.base H.includeFactor.comm H.includeFactor.over H.rigid (H.fixed y)
  rw [map_add,H.positive,H.negative,zero,mul_zero,zero_smul,add_zero]
  simpa only [mul_one] using (value.pullback H.five.middle H.five.classes H.five.base
    H.five.comm H.five.over).smul (H.c.val * H.atP y)

theorem choose [CharP k 2] (L : V.Square)
    (H : ∀ z, L.seq.Value V.onIdeal z 1 → Translates D s E t Y L z) :
    ∃ z, ∃ v : L.seq.Value V.onIdeal z 1, ∃ y a, (H z v).atNegP y = 0 ∧ (H z v).atP y ≠ 0 ∧
      a ≠ 0 ∧ D.Value s ((H z v).plus y + (H z v).minus y) a := by
  obtain ⟨z,v,_⟩ := L.witness
  exact ⟨z,v,(H z v).detect v⟩

end Translates
end
end ACSP.Inversion
