import ACSP.CechPointMap
import ACSP.CechBundleArrows

/-! # Composition on the kernels follows by cancellation -/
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

theorem identity {u : S.X₂ ⟶ (pushforward (𝟙 X)).obj S.X₂} (r : Rigid A A u)
    (e : u = (pushforwardId X).inv.app S.X₂) :
    r.ideal = (pushforwardId X).inv.app S.X₁ := by
  have : Mono S.f := A.ex.mono_f
  apply (cancel_mono ((pushforward (𝟙 X)).map S.f)).mp
  rw [r.square,e]
  exact (pushforwardId X).inv.naturality S.f

theorem composite (r : Rigid A B a) (t : Rigid B C b) (w : Rigid A C c)
    (e : g ≫ f = h) (eq : overComp e a b = c) :
    overComp e r.ideal t.ideal = w.ideal := by
  apply w.unique
  rw [← eq]
  have nat : (combineImages f e).hom.app V.X₁ ≫ (pushforward h).map V.f =
      (pushforward f).map ((pushforward g).map V.f) ≫ (combineImages f e).hom.app V.X₂ :=
    ((combineImages f e).hom.naturality V.f).symm
  unfold overComp
  rw [Category.assoc,Category.assoc,nat,← Category.assoc ((pushforward f).map t.ideal),
    ← Functor.map_comp,t.square,Functor.map_comp,Category.assoc,← Category.assoc,r.square,
    Category.assoc]

variable [CharP k 2]
theorem pull_identity {u : S.X₂ ⟶ (pushforward (𝟙 X)).obj S.X₂} (r : Rigid A A u)
    (van : affineAcyclic S.X₁) (e : u = (pushforwardId X).inv.app S.X₂)
    (x : firstCohomology p D S.X₁) :
    pullFirstOver (Category.id_comp p) D D van r.ideal x = x := by
  rw [pullFirstOver_identity,r.identity e,Iso.inv_hom_id_app]
  exact firstMap_identity p D S.X₁ x

theorem pull_comp (r : Rigid A B a) (t : Rigid B C b) (w : Rigid A C c)
    (hf : f ≫ p = p) (hg : g ≫ p = p) (hh : h ≫ p = p)
    (e : g ≫ f = h) (eq : overComp e a b = c)
    (vanT : affineAcyclic T.X₁) (vanV : affineAcyclic V.X₁)
    (x : firstCohomology p D S.X₁) :
    pullFirstOver hg D D vanV t.ideal (pullFirstOver hf D D vanT r.ideal x) =
      pullFirstOver hh D D vanV w.ideal x := by
  refine (pullFirstOver_comp D D D hf hg hh e vanT vanV _ _ x).trans ?_
  exact congrArg (fun m => pullFirstOver hh D D vanV m x) (r.composite t w e eq)

end PointSequence.Rigid

end
end ACSP.Inversion.ProjectivePair.Cech

