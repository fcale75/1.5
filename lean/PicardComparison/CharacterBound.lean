import ACSP.DeckCharacterBound

namespace ACSP.Polarization
noncomputable section

theorem character_bound {k G H I : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    [Finite H] (r : G →+ H) (χ : I → (G →+ Additive kˣ)) (inj : Function.Injective χ)
    (vanish : ∀ i, r.ker ≤ (χ i).ker) : Nat.card I ≤ Nat.card H := by
  let q := r.rangeRestrict
  have surj : Function.Surjective q := r.rangeRestrict_surjective
  have hs := Function.rightInverse_surjInv surj
  have ker (i : I) : q.ker ≤ (χ i).ker := fun x h =>
    vanish i (show r x = 0 from congrArg Subtype.val (show q x = 0 from h))
  let ψ := fun i => q.liftOfRightInverse _ hs ⟨χ i,ker i⟩
  have ev (i : I) (x : G) : ψ i (q x) = χ i x := q.liftOfRightInverse_comp_apply _ hs ⟨χ i,ker i⟩ x
  have sep : Function.Injective ψ := by
    intro i j e
    apply inj
    ext x
    rw [← ev,← ev,e]
  let t (a : I) : Multiplicative r.range →* k :=
    (Units.coeHom k : kˣ →* k).comp (ψ a).toMultiplicative
  have hr : Function.Injective t := by
    intro a b eq
    apply sep
    apply AddMonoidHom.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    exact DFunLike.congr_fun eq (.ofAdd x)
  let _ := Fintype.ofFinite (Multiplicative r.range)
  have h := (linearIndependent_monoidHom (Multiplicative r.range) k).comp t hr
  have : Finite I := h.finite
  let _ := Fintype.ofFinite I
  have le := h.fintype_card_le_finrank
  rw [Module.finrank_pi,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at le
  exact le.trans (Nat.card_le_card_of_injective (fun x : r.range => (x.val : H)) Subtype.val_injective)

end
end ACSP.Polarization

