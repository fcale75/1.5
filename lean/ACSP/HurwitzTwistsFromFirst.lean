import ACSP.HurwitzReadTwists

/-! # One pair of matrices suffices for all three characters

Both generators map to the same element of order three. To recover
the plain or squared action multiply every column by t² or t.
-/
namespace ACSP.Hurwitz.FiniteModel
open Machine
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (a : k)
variable {V : Type} [AddCommGroup V] [Module k V] (b : ℕ → V)

open LevelSpace Words Presentation
variable {G : Type} [Group G] {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (α : G →* V ≃ₗ[k] V) {t : k} (root : t^2+t+1 = 0)

omit [N.Normal] in
theorem retwisted_columns {p n : ℕ} (hp : p = 3 ∨ p = 5)
    (poly : a^(Formula.degree p) = 1+a) (size : count p = n*Formula.degree p)
    (ht : t = a^(if p = 3 then 1 else 5)) (hb : PowerBlocks a b n (Formula.degree p))
    (first : ColumnIdentity (R.coefficients α (character t root)) b (count p) (Formula.column p))
    (square : Bool) : ColumnIdentity
      (R.coefficients α (if square then (character t root)^2 else 1))
        b (count p) (otherColumn p square) := by
  intro g i hi
  have hg : character t root (PresentedGroup.of g) = t := by
    change t^(cubic (PresentedGroup.of g)).toAdd.val = t
    rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one]
  have col := first g i hi
  change character t root (PresentedGroup.of g) • α (R.p (PresentedGroup.of g)) (b i) =
    unpackBits b (count p) (Formula.column p g i) at col
  change (if square then (character t root)^2 else 1) (PresentedGroup.of g) •
      α (R.p (PresentedGroup.of g)) (b i) =
    unpackBits b (count p) (changeTwist p square (Formula.column p g i))
  rw [unpack_twist a b hp poly size hb,← ht,← col,hg,← mul_smul]
  cases square
  · simp only [Bool.false_eq_true,↓reduceIte,MonoidHom.one_apply]
    rw [← pow_succ,cube_scalar t root]
  simp [hg,sq]

end
end ACSP.Hurwitz.FiniteModel
