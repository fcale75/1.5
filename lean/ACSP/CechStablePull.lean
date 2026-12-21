import ACSP.CechStableTerms

/-! # Computing pullback on an atlas preserved by inversion -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)
    (M : X.Modules)
set_option maxHeartbeats 1000000

namespace Stable
local notation "P" => Scheme.Modules.pushforward s

attribute [local instance] resolution_flasque image_flasque
variable [CharP k 2]
    (over : s ≫ p = p) (R : ShortComplex X.Modules)
    [TopCat.Presheaf.IsFlasque R.X₂.presheaf]

theorem same_section (z : cycles p D ((P).obj R.X₁)) (w : cycles p D R.X₁)
    (e : terms p D R.X₁ 1 z.val = w.val) :
    changeStructureMap over R (pushedClass p D s R ((delta p D _).range.mkQ z)) =
      sectionComparison p D R ((delta p D _).range.mkQ w) := by
  let T := R.map (P)
  have : TopCat.Presheaf.IsFlasque T.X₂.presheaf := image_flasque s R
  obtain ⟨b,hb,h⟩ := terms_primitive p D T (LinearMap.mem_ker.mp z.property)
  obtain ⟨v,hv⟩ := glue p T.X₃ D _ h
  have src : sectionComparison p D T ((delta p D _).range.mkQ z) =
      (onSections p T.g ⊤).range.mkQ v :=
    (related_exists p D T _).choose_spec.unique ⟨z,b,v,rfl,rfl,hb,funext hv⟩
  change changeStructureMap over R (pushQuotient p s R
    (sectionComparison p D T ((delta p D _).range.mkQ z))) = _
  rw [src]
  refine (changeStructureMap_mk (R := R) over v).trans ?_
  symm
  refine (related_exists p D R _).choose_spec.unique
    ⟨w,terms p D R.X₂ 0 b,v,rfl,rfl,?_,?_⟩
  · rw [differential]
    exact (congrArg (terms p D R.X₂ 1) hb).trans
      ((natural p D _ R.f 1 z.val).trans (congrArg (onTerms p D R.f 1) e))
  · exact (global p D R.X₃ v).symm.trans ((congrArg (terms p D R.X₃ 0)
      (show globalMap p D T.X₃ v = _ from funext hv)).trans (natural p D _ R.g 0 b))

theorem pull_class (van : affineAcyclic M) (u : M ⟶ (P).obj M)
    (z w : cycles p D M)
    (e : terms p D M 1 (onTerms p D u 1 z.val) = w.val) :
    pullFirstOver over D D van u ((delta p D M).range.mkQ z) =
      (delta p D M).range.mkQ w := by
  apply (firstIdentification p D M van).injective
  rw [pullFirstOver_class]
  exact same_section p D over (resolutionOne M) (onCycles p D u z) w e

end Stable
end
end ACSP.Inversion.ProjectivePair.Cech

