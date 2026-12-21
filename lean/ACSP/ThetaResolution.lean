import ACSP.CechSectionNaturality
import ACSP.LiftOnDirectImage
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Extending a lift of a translation to an injective resolution

Two extensions have the same action on the quotient of global sections.
Their difference on the quotient sheaf factors through the middle sheaf.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}

set_option maxHeartbeats 800000

abbrev resolutionOne (L : Y.Modules) :=
  ShortComplex.mk _ _ (cokernel.condition (Injective.ι L))

theorem resolutionOne_exact (L : Y.Modules) : (resolutionOne L).ShortExact := {
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι L)) }

theorem translation_equivalence (t : Y ⟶ Y) [IsIso t] :
    (Scheme.Modules.pushforward t).IsEquivalence := by
  let e := CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward t)
    (Scheme.Modules.pushforward (inv t))
    (Scheme.Modules.pushforwardComp t (inv t) ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id t) ≪≫
      Scheme.Modules.pushforwardId Y).symm
    (Scheme.Modules.pushforwardComp (inv t) t ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id t) ≪≫
      Scheme.Modules.pushforwardId Y)
  exact e.isEquivalence_functor

def extendTheta [IsIso t] (α : L ⟶ (Scheme.Modules.pushforward t).obj L) :
    resolutionOne L ⟶ (resolutionOne L).map (Scheme.Modules.pushforward t) := by
  let H := Scheme.Modules.pushforward t
  have : H.IsEquivalence := translation_equivalence t
  let R := resolutionOne L
  let T := R.map H
  have : Injective T.X₂ := H.injective_obj (Injective.under L)
  let b := Injective.factorThru (α ≫ T.f) (Injective.ι L)
  have hb : R.f ≫ b = α ≫ T.f := Injective.comp_factorThru _ _
  have hz : Injective.ι L ≫ b ≫ T.g = 0 := by
    change R.f ≫ b ≫ T.g = 0
    rw [← Category.assoc,hb,Category.assoc,T.zero,comp_zero]
  exact ⟨α,b,cokernel.desc _ _ hz,hb.symm,(cokernel.π_desc _ _ hz).symm⟩

theorem extension_difference {T : ShortComplex Y.Modules} (a b : resolutionOne L ⟶ T)
    (h : a.τ₁ = b.τ₁) :
    ∃ d : (resolutionOne L).X₃ ⟶ T.X₂, a.τ₃ - b.τ₃ = d ≫ T.g := by
  let R := resolutionOne L
  have z : R.f ≫ (a.τ₂ - b.τ₂) = 0 := by
    rw [Preadditive.comp_sub,← a.comm₁₂,← b.comm₁₂,h,sub_self]
  let d := cokernel.desc (Injective.ι L) _ z
  have e : R.g ≫ d = a.τ₂ - b.τ₂ := cokernel.π_desc _ _ z
  have : Epi R.g := (resolutionOne_exact L).epi_g
  refine ⟨d,(cancel_epi R.g).mp ?_⟩
  rw [Preadditive.comp_sub,← a.comm₂₃,← b.comm₂₃,← Category.assoc,e,Preadditive.sub_comp]

variable {k : Type} [Field k] (p : Y ⟶ Spec (CommRingCat.of k))

theorem extension_independent {T : ShortComplex Y.Modules} (a b : resolutionOne L ⟶ T)
    (h : a.τ₁ = b.τ₁) : quotientMap p a = quotientMap p b := by
  obtain ⟨d,e⟩ := extension_difference a b h
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (onSections p (resolutionOne L).g ⊤).range.mkQ_surjective x
  change (Submodule.Quotient.mk (onSections p a.τ₃ ⊤ v) : sectionQuotient p T) =
    Submodule.Quotient.mk (onSections p b.τ₃ ⊤ v)
  rw [Submodule.Quotient.eq]
  refine ⟨onSections p d ⊤ v,?_⟩
  change onSections p (d ≫ T.g) ⊤ v = onSections p a.τ₃ ⊤ v - onSections p b.τ₃ ⊤ v
  rw [← e]
  rfl

end
end ACSP.Inversion.ProjectivePair.Cech

