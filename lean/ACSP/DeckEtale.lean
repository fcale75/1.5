import ACSP.DeckGraphs
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Translations on a finite étale cover

Transitivity over field-valued points suffices. The graph of each
translation is a section of an étale projection, hence open.
-/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

open CategoryTheory.Limits

theorem etale_section {a : X ⟶ Y} [Etale f] (h : a ≫ f = 𝟙 X) : IsOpenImmersion a := by
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion : MorphismProperty Scheme.{0})
      @Etale := by
    apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    intro A B g hg
    change IsOpenImmersion (Limits.pullback.diagonal g)
    infer_instance
  apply MorphismProperty.of_postcomp (W := @IsOpenImmersion) (W' := @Etale) a f ‹Etale f›
  rw [h]
  infer_instance

variable {G : Type} [Group G]

structure Translations (f : Y ⟶ X) (G : Type) [Group G] where
  d : G → (Y ⟶ Y)
  over : ∀ g, d g ≫ f = f
  one : d 1 = 𝟙 Y
  mul : ∀ g h, d (g*h) = d g ≫ d h
  transitive : ∀ {K : Type} [Field K] [IsAlgClosed K] (x y : Spec (CommRingCat.of K) ⟶ Y),
    x ≫ f = y ≫ f → ∃ g, x ≫ d g = y

variable (T : Translations f G)

def Translations.graph (g : G) : Y ⟶ Limits.pullback f f :=
  Limits.pullback.lift (𝟙 Y) (T.d g) (by rw [Category.id_comp,T.over])

theorem Translations.first (g : G) : T.graph g ≫ Limits.pullback.fst f f = 𝟙 Y :=
  Limits.pullback.lift_fst _ _ _

theorem Translations.second (g : G) : T.graph g ≫ Limits.pullback.snd f f = T.d g :=
  Limits.pullback.lift_snd _ _ _

theorem Translations.open_graph [Etale f] (g : G) : IsOpenImmersion (T.graph g) :=
  etale_section (T.first g)

theorem Translations.cover (z : (Limits.pullback f f : Scheme.{0})) : ∃ g y, T.graph g y = z := by
  let Z := Limits.pullback f f
  let K := AlgebraicClosure (Z.residueField z)
  let l : Spec (CommRingCat.of K) ⟶ Spec (Z.residueField z) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) K))
  let a := l ≫ Z.fromSpecResidueField z
  let x := a ≫ Limits.pullback.fst f f
  let y := a ≫ Limits.pullback.snd f f
  obtain ⟨g,hg⟩ := T.transitive (K := K) x y (by
    unfold x y
    simp only [Category.assoc,Limits.pullback.condition])
  have eq : x ≫ T.graph g = a := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc,T.first,Category.comp_id]
    · rw [Category.assoc,T.second,hg]
  let s : (Spec (CommRingCat.of K) : Scheme.{0}) := IsLocalRing.closedPoint K
  refine ⟨g,x s,?_⟩
  exact (congrArg (fun m : Spec (CommRingCat.of K) ⟶ Z => m s) eq).trans
    (Z.fromSpecResidueField_apply z (l s))

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
