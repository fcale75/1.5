import ACSP.DeckEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of an invariant morphism along an étale translation cover -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {G : Type} [Group G]
    [Etale f] (T : Translations f G)

theorem Translations.agree (u : Y ⟶ Z) (h : ∀ a, T.d a ≫ u = u) :
    pullback.fst f f ≫ u = pullback.snd f f ≫ u := by
  let 𝒰 : (pullback f f).OpenCover :=
    Scheme.Cover.mkOfCovers G (fun _ => Y) T.graph T.cover T.open_graph
  apply 𝒰.hom_ext
  intro a
  change G at a
  change T.graph a ≫ pullback.fst f f ≫ u = T.graph a ≫ pullback.snd f f ≫ u
  rw [← Category.assoc,T.first,Category.id_comp,← Category.assoc,T.second,h]

theorem Translations.descends [QuasiCompact f] [Surjective f]
    (u : Y ⟶ Z) (h : ∀ a, T.d a ≫ u = u) :
    ∃ v : X ⟶ Z, f ≫ v = u := by
  have compatible : ∀ {W : Scheme.{0}} (x y : W ⟶ Y), x ≫ f = y ≫ f → x ≫ u = y ≫ u := by
    intro W x y eq
    have e := congrArg (fun a => pullback.lift x y eq ≫ a) (T.agree u h)
    simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using e
  exact ⟨EffectiveEpi.desc f u compatible,EffectiveEpi.fac f u compatible⟩

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
