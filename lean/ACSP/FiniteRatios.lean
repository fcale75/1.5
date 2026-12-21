import ACSP.HalveDivisor

/-!
# Finite images modulo squares

If two elements have the same label, their quotient is required
to have image in a fixed finite set. Apply this first to the unit
group modulo squares, then to the ideal class of a half-divisor,
and finally to the parities at the exceptional primes.
-/
namespace ACSP.SquareClasses
noncomputable section

variable {X C L : Type} [Group C] {s : Set X} {f : X → C}

theorem finite_by_ratio [Finite L] (label : s → L) {D : Set C} (small : D.Finite)
    (h : ∀ x y : s, label x = label y → (f x.val)⁻¹ * f y.val ∈ D) :
    (f '' s).Finite := by
  let _ := (Set.toFinite (Set.range label)).to_subtype
  let _ := small.to_subtype
  let base : Set.range label → s := fun a => a.property.choose
  let values := fun x : Set.range label × D => f (base x.1).val * x.2.val
  apply (Set.finite_range values).subset
  rintro _ ⟨y,hy,rfl⟩
  let i : Set.range label := ⟨label ⟨y,hy⟩,⟨y,hy⟩,rfl⟩
  exact ⟨⟨i,⟨_,h (base i) ⟨y,hy⟩ i.property.choose_spec⟩⟩,mul_inv_cancel_left _ (f y)⟩

variable {U : Type} [CommGroup U] [Group.FG U]

theorem finite_exponent_two (χ : U →* C) (sq : ∀ u, χ u ^ 2 = 1) :
    (Set.range χ).Finite := by
  let H := (powMonoidHom 2 : U →* U).range
  have _ : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg U (by decide : 2 ≠ 0)
  rw [← Set.image_univ]
  apply finite_by_ratio (fun x => QuotientGroup.mk' H x.val) (Set.finite_singleton 1)
  intro x y eq
  obtain ⟨u,hu⟩ := QuotientGroup.eq.mp eq
  change u^2 = x.val⁻¹ * y.val at hu
  rw [← map_inv,← map_mul,← hu,map_pow,sq]
  exact Set.mem_singleton _

end
end ACSP.SquareClasses
