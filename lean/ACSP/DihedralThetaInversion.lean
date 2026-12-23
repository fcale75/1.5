import ACSP.DihedralThetaOperators

/-! # Theta symmetry and conjugation from the same pullback rule -/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T] [AddCommGroup M]
namespace ThetaOperators
variable {D : ThetaOperators k V T M} [Nontrivial V] {j : V ≃ₗ[k] V}
    (s : D.transports j (-AddMonoidHom.id M)) {p : ℕ}
    (odd : Odd p) (tors : ∀ x : M, p • x = 0)

def symmetry (s : D.transports j (-AddMonoidHom.id M)) : D.E.Symmetry where
  onto := D.onto
  s := s.act
  fix := s.scalars
  over x := s.over x

def oddTheta (s : D.transports j (-AddMonoidHom.id M)) (odd : Odd p)
    (tors : ∀ x : M, p • x = 0) : OddTheta p k V T M where
  E := D.E
  S := symmetry s
  odd := odd
  torsion := tors
  θ := D.op
  scalar := D.scalar

def inducedLift {g : V ≃ₗ[k] V} {u : M →+ M} (a : D.transports g u)
    (comm : ∀ v, j (g v) = g (j v)) :
    (oddTheta s odd tors).LiftOver g u where
  act := a.act
  proj := a.over
  conjugate := a.apply
  equiv := s.commute a (by intro z; simp) comm

end ThetaOperators
end
end ACSP.Arithmetic.Dihedral
