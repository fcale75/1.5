import ACSP.DeckEtale

/-! # Descent for line bundles under a transitive finite étale cover -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
open Scheme.Modules
noncomputable section
variable {X Y : Scheme.{0}} {f : Y ⟶ X} {t u : Y ⟶ Y} {M : X.Modules}

variable {G : Type} [Group G] (T : Translations f G)

theorem Translations.functions [IsFinite f] [Etale f] [Surjective f]
    (M : X.Modules) (U : X.Opens) (a : IsAffineOpen U) :
    onFunctions f M (fun g => deckAct (T.over g) M) U := by
  let _ := (f.app U).hom.toAlgebra
  have : ∀ g, IsOpenImmersion (T.graph g) := T.open_graph
  obtain ⟨e,inj,formula⟩ := graphs_detect (IsPullback.of_hasPullback f f)
    T.d T.over T.graph T.first T.second T.cover a
  exact ⟨faithful_on_preimage f a,fun g => deckRing (T.over g) U,e,inj,formula,
    fun g c x => deck_smul (T.over g) U c x⟩

def Translations.action [IsFinite f] [Etale f] [Surjective f]
    (h : locallyFreeOne M) : LineAction f M G where
  act g := deckAct (T.over g) M
  comp := by
    intro g j
    rw [deck_comp h]
    simp only [T.mul]
  fixed g := deck_fixed (T.over g) M
  affine := T.functions M

variable {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

def Translations.invariants [IsFinite f] [Etale f] [Surjective f]
    (h : locallyFreeOne M) : InvariantSections p M (directImage M f) G :=
  (T.action h).invariants p h

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
