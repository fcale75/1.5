import ACSP.CechBundleChain
import ACSP.CechRigidSquare
import ACSP.CechCompositeIso
import ACSP.RigidBundleUnique

/-! # Rigid pullbacks of line bundles commute over a commuting square -/
namespace ACSP.Inversion.ProjectivePair.Cech.PointSequence.Rigid
open AlgebraicGeometry CategoryTheory Scheme.Modules BundleChain
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {t : Z ⟶ Spec (CommRingCat.of k)}
    {o : X} {w : Y} {z : Z} {s : X ⟶ X} {v : Y ⟶ Y} {u : Z ⟶ Z}
    {D : Atlas X s o} {E : Atlas Y v w} {F : Atlas Z u z}
    {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules} {V : ShortComplex Z.Modules}
    {A : PointSequence p D S} {B : PointSequence q E T} {C : PointSequence t F V}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {a : S.X₂ ⟶ (pushforward f).obj T.X₂}
    {b : T.X₂ ⟶ (pushforward g).obj V.X₂}
set_option maxHeartbeats 1000000

theorem chain_rigid (r : Rigid A B a) (t : Rigid B C b) (e : g ≫ f = h) :
    Rigid A C (chain e a b) := by
  obtain ⟨u,hu,eu⟩ := r
  obtain ⟨v,hv,ev⟩ := t
  refine ⟨chain e u v,?_,?_⟩
  · have nat : (combineImages f e).hom.app V.X₂ ≫ (pushforward h).map V.g =
        (pushforward f).map ((pushforward g).map V.g) ≫ (combineImages f e).hom.app V.X₃ :=
      ((combineImages f e).hom.naturality V.g).symm
    unfold chain
    rw [Category.assoc,Category.assoc,nat,← Category.assoc ((pushforward f).map b),
      ← Functor.map_comp,hv,Functor.map_comp,Category.assoc,← Category.assoc,hu,Category.assoc]
  change ((combineImages f e).hom.app V.X₃).app ⊤ (v.app ⊤ (u.app ⊤ (A.trivialize 1))) =
    C.trivialize 1
  rw [eu,ev,combined_global]

variable {Y' : Scheme.{0}} {q' : Y' ⟶ Spec (CommRingCat.of k)}
    {w' : Y'} {v' : Y' ⟶ Y'} {E' : Atlas Y' v' w'}
    {T' : ShortComplex Y'.Modules} {B' : PointSequence q' E' T'}
    {f' : Y' ⟶ X} {g' : Z ⟶ Y'}
    {a' : S.X₂ ⟶ (pushforward f').obj T'.X₂}
    {b' : T'.X₂ ⟶ (pushforward g').obj V.X₂}
    (r : Rigid A B a) (l : Rigid B C b) (r' : Rigid A B' a') (l' : Rigid B' C b')
    (e : g ≫ f = g' ≫ f')
    [AlgebraicGeometry.IsIntegral Z] [UniversallyClosed t]
    {pt : Spec (CommRingCat.of k) ⟶ Z} (rat : pt ≫ t = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne V.X₂)

include r l r' l' rat free in
theorem chain_equal (i : (pullback f').obj S.X₂ ≅ T'.X₂) (j : (pullback g').obj T'.X₂ ≅ V.X₂)
    (hi : a' = alongSection i) (hj : b' = alongSection j) :
    chain e a b = chain rfl a' b' := by
  apply (r'.chain_rigid l' rfl).equal rat free (r.chain_rigid l e)
  exact ⟨compositeIso rfl i j,by rw [hi,hj]; exact composite_along rfl i j⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PointSequence.Rigid
