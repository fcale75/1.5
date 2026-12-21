import ACSP.ThetaCoefficients

/-!
# The weight-one representation of the theta group

Use matrices over the coordinate algebra and its tensor square.
Only the representation law, compatibility with base change and
the central character are needed for the matrix relation.
-/
namespace ACSP.Inversion.UniversalTheta
open TensorProduct Module
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

variable {k R T K U L I V : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V]
    {D : PolarizationDuality k R} {E : ThetaExtension R T K}
    {F : ThetaExtension (R ⊗[k] R) U L} {P : UniversalTheta D E F}

structure WeightOne (P : UniversalTheta D E F) (I : Type) [Fintype I] [DecidableEq I] where
  ρ : T →* Matrix I I R
  σ : U →* Matrix I I (R ⊗[k] R)
  pull : ∀ i x, σ (P.base i x) = (ρ x).map i
  scalar : ∀ a, σ (F.scalar a) = a.val • 1

namespace WeightOne
variable (W : P.WeightOne I)

theorem relation : ThetaMatrix.Relation (W.ρ P.s) D.e.val := by
  have h := congrArg W.σ P.commutator
  rw [map_mul, map_mul, map_mul, W.scalar, smul_mul_assoc, one_mul,
    W.pull, W.pull] at h
  exact h

theorem inverse : W.ρ P.s * W.ρ P.s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

variable [Nonempty I] (b : Basis I k V) (rr : finrank k V ^ 2 = finrank k R)

include W rr in
def operators : IrreducibleOperators k V :=
  ThetaMatrix.coefficients b W.relation W.inverse D.left (by rw [← finrank_eq_card_basis b, rr])

/-- A symmetry acts on the two groups of lifts over the identity on
the kernel, and its matrix intertwines the theta action. -/
structure Symmetry (W : P.WeightOne I) (b : Basis I k V) (g : Module.End k V) where
  u : E.OverIdentity
  v : F.OverIdentity
  compat : ∀ i x, P.base i (u.act x) = v.act (P.base i x)
  cov : ∀ x, (LinearMap.toMatrixAlgEquiv b g).map (algebraMap k R) * W.ρ x =
    W.ρ (u.act x) * (LinearMap.toMatrixAlgEquiv b g).map (algebraMap k R)

theorem Symmetry.commute {g : Module.End k V} (S : W.Symmetry b g) (A : Module.End k V)
    (ha : A ∈ (W.operators b rr).operators) : Commute g A := by
  have h := S.cov P.s
  rw [P.fixed S.u S.v S.compat] at h
  exact ThetaMatrix.commute b W.relation W.inverse D.left
    (by rw [← finrank_eq_card_basis b, rr]) g h A ha

end WeightOne
end
end ACSP.Inversion.UniversalTheta
