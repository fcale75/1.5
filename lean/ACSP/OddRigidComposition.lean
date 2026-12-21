import ACSP.OddOriginData
import ACSP.RigidBundleComposition

/-! # The scalar and composition laws on the rigidified powers of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj
open LocalFrameMap
noncomputable section

variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]

set_option maxHeartbeats 800000

namespace OddCohomology
open scoped Classical

variable {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    (L : X.left.Modules) 

namespace OriginData
variable {D L} (A : OriginData D L)

theorem rigid_times (a j : OddIndex) :
    (A.point j).Rigid (A.point (a*j)) (bundleTransition L (times_mul a j)) := by
  have aux (b : OddIndex) (d : times X b ≫ times X j = times X (a*j)) (e : b = a)
      (r : (A.point j).Rigid (A.point (a*j)) (bundleTransition L d)) :
      (A.point j).Rigid (A.point (a*j)) (bundleTransition L (times_mul a j)) := by
    subst b
    exact r
  exact aux _ _ (ratio_unique (a.divides j) a rfl) (A.rigid (a.divides j))

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L) {i j l m : OddIndex} {f g h : X.left ⟶ X.left}
    {a : bundle L i ⟶ (Scheme.Modules.pushforward f).obj (bundle L j)}
    {b : bundle L j ⟶ (Scheme.Modules.pushforward g).obj (bundle L l)}
    {c : bundle L i ⟶ (Scheme.Modules.pushforward h).obj (bundle L m)}

include free in
theorem rigid_equal (r : (A.point i).Rigid (A.point j) a)
    (t : (A.point i).Rigid (A.point m) c)
    (iso : ∃ u : (Scheme.Modules.pullback h).obj (bundle L i) ≅ bundle L m,
      c = alongSection u)
    (base : f = h) (index : j = m) : HEq a c := by
  subst h m
  let z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X := 1
  exact heq_of_eq (t.equal (Over.w z) (free_bundle L free j) r iso)

include free in
theorem rigid_scalar (u : OddIndex) {v : bundle L i ⟶
      (Scheme.Modules.pushforward f).obj (bundle L (u*i))}
    (r : (A.point i).Rigid (A.point (u*i)) v) (base : f = times X u) :
    HEq v (bundleTransition L (times_mul u i)) :=
  A.rigid_equal free r (A.rigid_times u i) ⟨transitionIso L _,rfl⟩ base rfl

include free in
theorem rigid_composite (r : (A.point i).Rigid (A.point j) a)
    (t : (A.point j).Rigid (A.point l) b) (w : (A.point i).Rigid (A.point m) c)
    (iso : ∃ u : (Scheme.Modules.pullback h).obj (bundle L i) ≅ bundle L m,
      c = alongSection u)
    (base : g ≫ f = h) (index : l = m) : HEq (overComp base a b) c :=
  A.rigid_equal free (r.over_comp t base) w iso rfl index

end OriginData
end OddCohomology

end
end ACSP.Inversion.ProjectivePair.Cech

