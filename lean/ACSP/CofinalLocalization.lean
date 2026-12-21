import ACSP.LocalizedFixedVectors

/-! # Detecting vanishing of a localization on a family of submodules

The modules need not be finite dimensional, and the cofinal family
is allowed to depend on the chosen multiplicative set. -/
namespace ACSP.Picard
open Filter
noncomputable section
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem localization_cofinal_iff (S : Submonoid R) (B : ℕ → Submodule R V)
    (cover : ∀ x : V, ∀ᶠ n in atTop, x ∈ B n) :
    Subsingleton (LocalizedModule S V) ↔
      ∃ᶠ n in atTop, Subsingleton (LocalizedModule S (B n)) := by
  constructor
  · intro van
    apply Filter.Eventually.frequently
    filter_upwards with n
    have inj : Function.Injective (fractionMap S (B n).subtype) :=
      IsLocalizedModule.map_injective S _ _ _ (B n).subtype_injective
    exact ⟨fun x y => inj (van.elim _ _)⟩
  intro h
  have zero (x : LocalizedModule S V) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨n,van,hv⟩ := (h.and_eventually (cover v)).exists
      let b : B n := ⟨v,hv⟩
      have e : LocalizedModule.mk b s = LocalizedModule.mk (0 : B n) s := van.elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp e
      rw [← LocalizedModule.zero_mk s]
      exact LocalizedModule.mk_eq.mpr ⟨a,congrArg (B n).subtype ha⟩
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end ACSP.Picard
