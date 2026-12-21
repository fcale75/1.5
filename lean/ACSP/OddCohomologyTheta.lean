import ACSP.OddCohomologyLimit
import ACSP.OddTorsion

/-! # Theta actions in the direct limit

The bundle lifts and their compatibility under multiplication are
geometric data. The representations, their common ambient space
and the compatibility of their actions are constructed here.
-/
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

structure Lifts (L : X.left.Modules) where
  T : OddIndex → Type
  K : OddIndex → Type
  [groupT : ∀ j, Group (T j)]
  [groupK : ∀ j, Group (K j)]
  C : ∀ j, ThetaExtension k (T j) (K j)
  S : ∀ j, (C j).Symmetry
  action : ∀ j, ThetaLinearization X.hom (bundle L j) (C j)

attribute [instance] Lifts.groupT Lifts.groupK

namespace Lifts
variable {L} (B : Lifts L)

def compatible (a j : OddIndex) (g : B.T j) (h : B.T (a*j)) : Prop :=
  ∃ sq : (B.action (a*j)).translate h ≫ times X a = times X a ≫ (B.action j).translate g,
    (B.action j).lift g ≫ (Scheme.Modules.pushforward ((B.action j).translate g)).map
        (bundleTransition L (times_mul a j)) =
      bundleTransition L (times_mul a j) ≫ pushLift sq ((B.action (a*j)).lift h)

structure Graphs (B : Lifts L) where
  graph : ∀ a j : OddIndex, ThetaExtension.Symmetry.Pullback (B.S j) (B.S (a*j))
  lifts : ∀ a j g h, (g,h) ∈ (graph a j).graph → B.compatible a j g h

variable [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : oddEtale X) (free : locallyFreeOne L)

def level (j : OddIndex) : OddLevel k (Limit D L van) :=
  (B.action j).level (W := space D L van j) D (van j) (identify D L van et free j) (B.S j)

theorem exhaust (z : Limit D L van) : ∃ j, z ∈ (B.level D van et free j).space :=
  cover D L van z

theorem realize (a j : OddIndex) (x : H D L j) :
    (identify D L van et free (a*j) (multiplier D L van a j x)).val =
      (identify D L van et free j x).val :=
  inc_multiplier D L van a j x

def transfer (P : B.Graphs) (a j : OddIndex) :
    (B.level D van et free j).Pull (B.level D van et free (a*j)) LinearMap.id :=
  ThetaLinearization.levelPull (W := space D L van j) (W' := space D L van (a*j)) D D (van j) (van (a*j)) (bundleTransition L (times_mul a j))
    (Over.w ((𝟙 X)^a.n)) (B.action j) (B.action (a*j))
    (identify D L van et free j) (identify D L van et free (a*j))
    (P.graph a j) (P.lifts a j) LinearMap.id (fun x => (realize D van et free a j x).symm)

theorem transfer_graph (P : B.Graphs) (a j : OddIndex) :
    (B.transfer D van et free P a j).graph.graph = (P.graph a j).graph := rfl

end Lifts
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

