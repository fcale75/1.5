import ACSP.InvariantAffineCharts
import Mathlib.AlgebraicGeometry.Gluing

/-! # The diagram of affine quotients and its open immersions -/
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

abbrev target (U : D.Chart) : Scheme := (D.restricted U).quotient.left

abbrev proj (U : D.Chart) : U.val.toScheme ⟶ D.target U := (D.restricted U).projection

instance finite_proj (U : D.Chart) : IsFinite (D.proj U) :=
  (D.restricted U).quotient_cover.1

instance etale_proj (U : D.Chart) : Etale (D.proj U) :=
  (D.restricted U).quotient_cover.2.1

instance surj_proj (U : D.Chart) : Surjective (D.proj U) :=
  (D.restricted U).quotient_cover.2.2

instance epi_proj (U : D.Chart) : Epi (D.proj U) :=
  Flat.epi_of_flat_of_surjective _

theorem transition_exists (h : U ≤ V) :
    ∃ j : D.target U ⟶ D.target V, D.proj U ≫ j = D.incl h ≫ D.proj V := by
  apply (D.restricted U).descend
  intro g
  change (D.act U g).left ≫ D.incl h ≫ D.proj V = _
  rw [← Category.assoc,D.equivariant,Category.assoc]
  exact congrArg (D.incl h ≫ ·) ((D.restricted V).invariant g)

def transition (h : U ≤ V) : D.target U ⟶ D.target V :=
  (D.transition_exists h).choose

theorem proj_transition (h : U ≤ V) :
    D.proj U ≫ D.transition h = D.incl h ≫ D.proj V :=
  (D.transition_exists h).choose_spec

theorem transition_open (h : U ≤ V) :
    IsOpenImmersion (D.transition h) ∧
    D.proj V ⁻¹' Set.range (D.transition h) = Set.range (D.incl h) := by
  exact open_comparison (p := D.proj V) (q := D.proj U) (D.restricted V).deck
    (D.restricted U).deck (D.incl h) (D.equivariant h) _ (D.proj_transition h)

def diagram : D.Chart ⥤ Scheme where
  obj := D.target
  map f := D.transition (leOfHom f)
  map_id U := by
    have e : D.incl (le_refl U) = 𝟙 U.val.toScheme := by
      rw [← cancel_mono U.val.ι,D.incl_ι]
      exact (Category.id_comp U.val.ι).symm
    rw [← cancel_epi (D.proj U),D.proj_transition,e,Category.comp_id]
    exact Category.id_comp _
  map_comp {U V W} f g := by
    have e : D.incl (leOfHom (f ≫ g)) = D.incl (leOfHom f) ≫ D.incl (leOfHom g) := by
      rw [← cancel_mono W.val.ι,D.incl_ι,Category.assoc,D.incl_ι,D.incl_ι]
    rw [← cancel_epi (D.proj U),← Category.assoc,D.proj_transition,D.proj_transition,
      Category.assoc,D.proj_transition,e,Category.assoc]

instance open_map {U V : D.Chart} (f : U ⟶ V) : IsOpenImmersion (D.diagram.map f) :=
  (D.transition_open (leOfHom f)).1

end FreeRightAction
end
end ACSP.FreeAction
