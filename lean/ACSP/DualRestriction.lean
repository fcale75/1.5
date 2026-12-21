import ACSP.QuadraticDualBound

/-! # Counting quadratic characters trivial on a subgroup -/
namespace ACSP.QuadraticForms
noncomputable section
open Hecke

variable {A G L : Type} [CommGroup A] [CommGroup G] [CommGroup L]
  [Finite A] [Finite G] [Finite L]

omit [Finite A] in
theorem restriction_order (size : Nat.card G = Nat.card A)
    (f : A →* L) (j : L →* G) (inj : Function.Injective j) :
    Nat.card (G ⧸ j.range) ≤ Nat.card f.ker := by
  have eq : Nat.card L = Nat.card j.range :=
    Nat.card_congr (MonoidHom.ofInjective inj).toEquiv
  have le : Nat.card (A ⧸ f.ker) ≤ Nat.card j.range := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,← eq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := j.range))
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup,size,
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,mul_comm _ (Nat.card f.ker)]
  exact Nat.mul_le_mul_left _ le

theorem dual_restriction (size : Nat.card G = Nat.card A)
    (f : A →* L) (j : L →* G) (inj : Function.Injective j)
    (e : A → (G →* C2)) (he : Function.Injective e)
    (h : ∀ a ∈ f.ker, j.range ≤ (e a).ker)
    (χ : G →* C2) (triv : j.range ≤ χ.ker) :
    ∃ a ∈ f.ker, e a = χ := by
  let b : f.ker → ((G ⧸ j.range) →* C2) :=
    fun a => QuotientGroup.lift _ (e a.val) (h a.val a.property)
  have bi : Function.Injective b := by
    intro x y eq
    exact Subtype.ext (he (MonoidHom.ext fun z => DFunLike.congr_fun eq (QuotientGroup.mk' _ z)))
  obtain ⟨a,ha⟩ := dual_surjective b bi (restriction_order size f j inj)
    (QuotientGroup.lift _ χ triv)
  exact ⟨a.val,a.property,MonoidHom.ext fun z => DFunLike.congr_fun ha (QuotientGroup.mk' _ z)⟩

end
end ACSP.QuadraticForms
