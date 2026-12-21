import ACSP.CechPointComposition
import ACSP.OddEvaluationLevels

/-! # The tower of evaluation extensions from the sheaf sequences -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable [CharP k 2] {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) (van : ∀ j : OddIndex, affineAcyclic (bundle L j))


/-- At every odd level take the kernel of evaluation and a
trivialization of the quotient supported at the origin. -/
structure OriginData where
  ideal : OddIndex → X.left.Modules
  fiber : OddIndex → X.left.Modules
  sub : ∀ j, ideal j ⟶ bundle L j
  value : ∀ j, bundle L j ⟶ fiber j
  zero : ∀ j, sub j ≫ value j = 0
  point : ∀ j, PointSequence X.hom D (ShortComplex.mk _ _ (zero j))
  acyclic : ∀ j, affineAcyclic (ideal j)
  rigid : ∀ {i j : OddIndex} (h : i ≤ j),
    (point i).Rigid (point j) (bundleTransition L (step_eq h))

namespace OriginData
variable {D L} (A : OriginData D L)

abbrev M (j : OddIndex) := firstCohomology X.hom D (A.ideal j)

def move (i j : OddIndex) (h : i ≤ j) : A.M i →ₗ[k] A.M j :=
  pullFirstOver (Over.w ((𝟙 X)^(ratio h).n)) D D (A.acyclic j) (A.rigid h).ideal

theorem move_self (i : OddIndex) (x : A.M i) : A.move i i le_rfl x = x := by
  have aux (f : X.left ⟶ X.left) (e : f = 𝟙 _) (hf : f ≫ X.hom = X.hom)
      (d : f ≫ times X i = times X i)
      (r : (A.point i).Rigid (A.point i) (bundleTransition L d)) :
      pullFirstOver hf D D (A.acyclic i) r.ideal x = x := by
    subst f
    exact r.pull_identity (A.acyclic i) (transition_identity L _) x
  have eq : times X (ratio (le_refl i)) = 𝟙 _ := by
    rw [ratio_unique _ 1 (_root_.one_mul i).symm,times,OddIndex.n_one,pow_one]
    rfl
  exact aux _ eq _ _ (A.rigid le_rfl)

theorem move_move {i j l : OddIndex} (h : i ≤ j) (r : j ≤ l) (x : A.M i) :
    A.move j l r (A.move i j h x) = A.move i l (h.trans r) x :=
  (A.rigid h).pull_comp (A.rigid r) (A.rigid (h.trans r))
    (Over.w ((𝟙 X)^(ratio h).n)) (Over.w ((𝟙 X)^(ratio r).n))
    (Over.w ((𝟙 X)^(ratio (h.trans r)).n)) (step_comp h r)
    (transition_composite L (step_eq h) (step_comp h r) (step_eq r) (step_eq (h.trans r)))
    (A.acyclic j) (A.acyclic l) x

def tower : PointedTower D L van where
  middle := A.M
  ev j := (A.point j).extension
  changeLevel := A.move
  law := { map_self := A.move_self, map_map := fun _ _ _ => A.move_move }
  rigid _ j h c := (A.rigid h).connect (Over.w ((𝟙 X)^(ratio h).n)) (A.acyclic j) c
  forget _ j h x := (A.rigid h).forget (Over.w ((𝟙 X)^(ratio h).n)) (A.acyclic j) (van j) x

end OriginData
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

