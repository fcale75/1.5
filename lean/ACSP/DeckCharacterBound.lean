import ACSP.DeckClassInjection

/-! # Bounding the classes killed by pullback using independence of characters -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
noncomputable section
variable {k G Y D : Type} [Field k] [AddCommGroup G] [Finite G]

theorem exhaust_by_characters (χ : D → (G →+ Additive kˣ)) (sep : Function.Injective χ)
    (f : Y → D) (inj : Function.Injective f) (size : Nat.card G = Nat.card Y) :
    Function.Surjective f := by
  let r (a : D) : Multiplicative G →* k :=
    (Units.coeHom k : kˣ →* k).comp (χ a).toMultiplicative
  have hr : Function.Injective r := by
    intro a b eq
    apply sep
    apply AddMonoidHom.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    exact DFunLike.congr_fun eq (.ofAdd x)
  let _ := Fintype.ofFinite (Multiplicative G)
  have h := (linearIndependent_monoidHom (Multiplicative G) k).comp r hr
  have : Finite D := h.finite
  let _ := Fintype.ofFinite D
  have le := h.fintype_card_le_finrank
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at le
  have b : Nat.card D ≤ Nat.card G := le
  exact ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) (b.trans size.le)⟩).2

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
