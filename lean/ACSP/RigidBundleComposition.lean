import ACSP.RigidBundleUnique

/-! # Composition preserves the chosen map on the fiber -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

namespace PointSequence.Rigid
open Scheme.Modules
variable {T V : ShortComplex X.Modules} {f g h : X ⟶ X}
    {A : PointSequence p D S} {B : PointSequence p D T} {C : PointSequence p D V}
    {a : S.X₂ ⟶ (pushforward f).obj T.X₂}
    {b : T.X₂ ⟶ (pushforward g).obj V.X₂}
    {c : S.X₂ ⟶ (pushforward h).obj V.X₂}

theorem over_comp (r : Rigid A B a) (t : Rigid B C b) (e : g ≫ f = h) :
    Rigid A C (overComp e a b) := by
  obtain ⟨u,hu,eu⟩ := r
  obtain ⟨v,hv,ev⟩ := t
  refine ⟨overComp e u v,?_,?_⟩
  · have nat : (combineImages f e).hom.app V.X₂ ≫ (pushforward h).map V.g =
        (pushforward f).map ((pushforward g).map V.g) ≫ (combineImages f e).hom.app V.X₃ :=
      ((combineImages f e).hom.naturality V.g).symm
    unfold overComp
    rw [Category.assoc,Category.assoc,nat,← Category.assoc ((pushforward f).map b),
      ← Functor.map_comp,hv,Functor.map_comp,Category.assoc,← Category.assoc,hu,Category.assoc]
  change ((combineImages f e).hom.app V.X₃).app ⊤ (v.app ⊤ (u.app ⊤ (A.trivialize 1))) =
    C.trivialize 1
  rw [eu,ev,combined_global]

theorem comp_eq [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    {z : Spec (CommRingCat.of k) ⟶ X} (rat : z ≫ p = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne V.X₂)
    (r : Rigid A B a) (t : Rigid B C b) (w : Rigid A C c)
    (iso : ∃ i : (pullback h).obj S.X₂ ≅ V.X₂, c = alongSection i)
    (e : g ≫ f = h) :
    overComp e a b = c :=
  w.equal rat free (r.over_comp t e) iso

end PointSequence.Rigid

end
end ACSP.Inversion.ProjectivePair.Cech

