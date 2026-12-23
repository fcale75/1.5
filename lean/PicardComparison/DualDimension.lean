import GroupProjective
import ACSP.IsogenyDegreeTower

/-! # Comparing the two dimension conventions for the dual variety -/
namespace ACSP.PicardDual
open CategoryTheory AlgebraicGeometry FiniteDegree
open OAI.NumberTheory.Transcendence
noncomputable section
variable {k : Type} [Field k] {A D : AGp (Sp k)}

theorem dimension (a : A.AbVar) (d : D.AbVar) (eq : D.dim = A.dim) :
    numericalDimension D.over = numericalDimension A.over := by
  have e := d.toGood.topologicalKrullDim.trans
    ((congrArg (fun n : ℕ => (n : WithBot ℕ∞)) eq).trans a.toGood.topologicalKrullDim.symm)
  rw [Scheme.topologicalKrullDim_eq,Scheme.topologicalKrullDim_eq] at e
  exact congrArg (fun n : WithBot ℕ∞ => (n.unbotD 0).toNat) e

theorem integral (d : D.AbVar) : AlgebraicGeometry.IsIntegral D.over.left := by
  have h : GeometricallyIntegral D.alg.π := d.toGood.geomIntegral
  have e : AlgebraicGeometry.IsIntegral D.alg.X :=
    GeometricallyIntegral.isIntegral_of_subsingleton D.alg.π
  exact e

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.dimension
