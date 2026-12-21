import ACSP.OddOriginData

/-! # Pullback on the ideal for a general endomorphism -/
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

namespace OriginData
variable {D L} (A : OriginData D L)

variable {i j l m : OddIndex} {f g h : X.left ⟶ X.left}
    {a : bundle L i ⟶ (Scheme.Modules.pushforward f).obj (bundle L j)}
    {b : bundle L j ⟶ (Scheme.Modules.pushforward g).obj (bundle L l)}
    {c : bundle L i ⟶ (Scheme.Modules.pushforward h).obj (bundle L m)}

def pullIdeal (hf : f ≫ X.hom = X.hom) (r : (A.point i).Rigid (A.point j) a) :
    A.M i →ₗ[k] A.M j :=
  pullFirstOver hf D D (A.acyclic j) r.ideal

theorem pull_move (hf : f ≫ X.hom = X.hom) (r : (A.point i).Rigid (A.point j) a)
    (d : i ≤ j) (e : f = times X (ratio d)) (eq : HEq a (bundleTransition L (step_eq d)))
    (x : A.M i) : A.pullIdeal hf r x = A.move i j d x := by
  subst f
  have u : a = bundleTransition L (step_eq d) := eq_of_heq eq
  subst a
  rfl

theorem pull_composite (hf : f ≫ X.hom = X.hom) (hg : g ≫ X.hom = X.hom)
    (hh : h ≫ X.hom = X.hom) (r : (A.point i).Rigid (A.point j) a)
    (t : (A.point j).Rigid (A.point l) b) (w : (A.point i).Rigid (A.point m) c)
    (e : g ≫ f = h) (index : m = l) (eq : HEq (overComp e a b) c) (x : A.M i) :
    HEq (A.pullIdeal hh w x) (A.pullIdeal hg t (A.pullIdeal hf r x)) := by
  subst m
  exact heq_of_eq (r.pull_comp t w hf hg hh e (eq_of_heq eq)
    (A.acyclic j) (A.acyclic l) x).symm

end OriginData
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

