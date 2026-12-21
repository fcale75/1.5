import ACSP.LocalSquareCongruence

/-! # Reducing the count of square classes to a count of roots of one -/
namespace ACSP.QuadraticForms
noncomputable section
open SquareClasses
variable {G H : Type} [CommGroup G] [CommGroup H]

theorem reduction_squares (f : G →* H) [Finite H]
    (small : f.ker ≤ (powMonoidHom 2 : G →* G).range) :
    0 < modSquares G ∧ modSquares G ≤ Nat.card (powMonoidHom 2 : f.range →* f.range).ker := by
  let A := (powMonoidHom 2 : G →* G).range
  let B := (powMonoidHom 2 : f.range →* f.range).range
  have le : A ≤ B.comap f.rangeRestrict := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.rangeRestrict x,(map_pow f.rangeRestrict x 2).symm⟩
  let g := QuotientGroup.map A B f.rangeRestrict le
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_one _).mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A z
    change (QuotientGroup.mk (f.rangeRestrict x) : f.range ⧸ B) = 1 →
      (QuotientGroup.mk x : G ⧸ A) = 1
    rw [QuotientGroup.eq_one_iff,QuotientGroup.eq_one_iff]
    rintro ⟨⟨_,⟨y,rfl⟩⟩,e⟩
    have hy : f y ^ 2 = f x := congrArg Subtype.val e
    have h : x / y^2 ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_div,map_pow,hy,div_self']
    simpa only [div_mul_cancel] using A.mul_mem (small h) (show y^2 ∈ A from ⟨y,rfl⟩)
  have := Finite.of_injective g inj
  rw [← modSquares_finite]
  exact ⟨Nat.card_pos (α := G ⧸ A),Nat.card_le_card_of_injective g inj⟩

theorem count_by_representatives {A B C : Type} [Finite B] (i : A → C)
    (inj : Function.Injective i) (g : B → C) (cover : ∀ x, ∃ y, g y = i x) :
    Nat.card A ≤ Nat.card B := by
  choose f hf using cover
  exact Nat.card_le_card_of_injective f fun a b h =>
    inj ((hf a).symm.trans ((congrArg g h).trans (hf b)))

end
end ACSP.QuadraticForms
