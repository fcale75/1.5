import ACSP.DihedralSectionAverage
import ACSP.DeckLineBundle

/-! # Injectivity of pullback under a finite étale translation cover -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Scheme.Modules
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] extFirst
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {f : Y ⟶ X}
    {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules}
open LocalFrameMap
variable {G : Type} [Group G] [Fintype G]

theorem cover_injective [IsFinite f] [Etale f] [Surjective f] (hf : f ≫ p = q)
    (T : Translations f G) (unit : (Fintype.card G : k) ≠ 0)
    (free : locallyFreeOne L) (i : (Scheme.Modules.pullback f).obj L ≅ M) :
    Function.Injective (induced hf (alongSection i)) := by
  let A := T.invariants p free
  let b := (pushforward f).map i.inv
  have eq : alongSection i ≫ b = A.pull := by
    unfold b alongSection
    erw [Adjunction.homEquiv_unit,Category.assoc,← Functor.map_comp,Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,Category.comp_id]
    rfl
  have split : forgetLift (alongSection i) ≫ ((additiveSheaf X).map b ≫ A.retraction) =
      𝟙 ((additiveSheaf X).obj L) := by
    change (additiveSheaf X).map (alongSection i) ≫ _ = _
    erw [← Category.assoc,← Functor.map_comp,eq,A.split unit]
  intro x y h
  have w := congrArg (identify q M) h
  rw [induced_apply,induced_apply] at w
  exact (identify p L).injective (split_injection (forgetLift (alongSection i)) _ split w)

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
