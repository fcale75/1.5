import ACSP.CechBundleChain
import ACSP.CechPointMap

/-! # A commutative square of rigidified maps gives a square on ideal cohomology -/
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

theorem chain_sub (r : Rigid A B a) (l : Rigid B C b) (e : g ≫ f = h) :
    chain e r.ideal l.ideal ≫ (pushforward h).map V.f = S.f ≫ chain e a b := by
  have nat : (combineImages f e).hom.app V.X₁ ≫ (pushforward h).map V.f =
      (pushforward f).map ((pushforward g).map V.f) ≫ (combineImages f e).hom.app V.X₂ :=
    ((combineImages f e).hom.naturality V.f).symm
  unfold chain
  rw [Category.assoc,Category.assoc,nat,← Category.assoc ((pushforward f).map l.ideal),
    ← Functor.map_comp,l.square,Functor.map_comp,Category.assoc,← Category.assoc,r.square,
    Category.assoc]

variable {Y' : Scheme.{0}} {q' : Y' ⟶ Spec (CommRingCat.of k)}
    {w' : Y'} {v' : Y' ⟶ Y'} {E' : Atlas Y' v' w'}
    {T' : ShortComplex Y'.Modules} {B' : PointSequence q' E' T'}
    {f' : Y' ⟶ X} {g' : Z ⟶ Y'}
    {a' : S.X₂ ⟶ (pushforward f').obj T'.X₂}
    {b' : T'.X₂ ⟶ (pushforward g').obj V.X₂}
    (r : Rigid A B a) (l : Rigid B C b) (r' : Rigid A B' a') (l' : Rigid B' C b')
    (e : g ≫ f = g' ≫ f') (eq : chain e a b = chain rfl a' b')

include eq in
theorem ideal_square : chain e r.ideal l.ideal = chain rfl r'.ideal l'.ideal := by
  have : Mono V.f := C.ex.mono_f
  apply (cancel_mono ((pushforward (g' ≫ f')).map V.f)).mp
  rw [chain_sub,chain_sub,eq]

variable [CharP k 2]

include eq in
theorem pull_square (hf : f ≫ p = q) (hg : g ≫ q = t)
    (hf' : f' ≫ p = q') (hg' : g' ≫ q' = t)
    (ac : affineAcyclic T.X₁) (ac' : affineAcyclic T'.X₁) (van : affineAcyclic V.X₁)
    (x : firstCohomology p D S.X₁) :
    pullFirstOver hg E F van l.ideal (pullFirstOver hf D E ac r.ideal x) =
    pullFirstOver hg' E' F van l'.ideal (pullFirstOver hf' D E' ac' r'.ideal x) := by
  have hm : (g' ≫ f') ≫ p = t := by rw [Category.assoc,hf',hg']
  rw [pullFirstOver_comp D E F hf hg hm e ac van,
    pullFirstOver_comp D E' F hf' hg' hm rfl ac' van]
  exact congrArg (fun m => pullFirstOver hm D F van m x) (ideal_square r l r' l' e eq)

end
end ACSP.Inversion.ProjectivePair.Cech.PointSequence.Rigid
