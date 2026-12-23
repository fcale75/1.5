import ACSP.OrbitGlobalCover
import ACSP.FiniteFreeQuotient

/-! # Quotients of proper schemes by free actions of finite constant groups

The only neighbourhood condition is that each orbit lies in an affine open.
No assumption on the group order in the base field is used.
-/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair.Cech
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
variable {Y : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 1600000

namespace FreeRightAction
variable (D : FreeRightAction G Y)
variable [Finite G] {U V W : D.Chart}
open CategoryTheory.Limits
variable [Y.left.IsSeparated]

theorem quotient_exists (cover : ∀ y : Y.left, ∃ U : D.Chart, y ∈ U.val) :
    ∃ (X : Over S) (f : Y ⟶ X),
      IsFinite f.left ∧ Etale f.left ∧ Surjective f.left ∧ OrbitMap f D.d := by
  obtain ⟨fin,et,sur⟩ := D.global_cover cover
  obtain ⟨b,hb⟩ := (D.global_deck cover).descends Y.hom (fun g => Over.w (D.d g))
  let f : Y ⟶ Over.mk b := Over.homMk (D.globalMap cover) hb
  refine ⟨_,f,fin,et,sur,D.one,D.comp,fun g => ?_,fun x y eq => ?_⟩
  · ext1
    exact D.global_invariant cover g
  · obtain ⟨g,hg⟩ := D.global_fiber cover x.left y.left (congrArg Over.Hom.left eq)
    refine ⟨g,?_⟩
    ext1
    exact hg

end FreeRightAction

theorem proved_free_quotients (k : Type) [Field k] : freeFiniteQuotients k := by
  intro Y _ _ G _ _ d one comp free aff
  have : Y.left.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from Y.hom]
    infer_instance
  let D : FreeRightAction G Y := ⟨d,one,comp,free⟩
  exact D.quotient_exists (D.chart_cover aff)

theorem proved_separable_quotients (k : Type) [Field k] [IsAlgClosed k] :
    separableQuotients k :=
  (proved_free_quotients k).separable

end
end ACSP.FreeAction
