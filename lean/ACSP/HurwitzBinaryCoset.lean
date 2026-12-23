import ACSP.HurwitzBinaryProduct

/-! # Extending a lift across two cosets -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

theorem adjoin (p : E →* G) (U : Subgroup G) (s : L →* E) (a : E)
    (square : ∃ z, a*a = s z) (inter : ∀ x, ∃ y, s x * a = a * s y)
    (inj : Function.Injective (p.comp s))
    (sep : ∀ x y, p (s x) ≠ p a * p (s y))
    (cover : ∀ g : U, ∃ x, g.val = p (s x) ∨ g.val = p a * p (s x)) :
    Lifts p U.subtype := by
  let S (b : E) := ∃ x, b = s x ∨ b = a*s x
  have mul {b c : E} (hb : S b) (hc : S c) : S (b*c) := by
    obtain ⟨x,rfl|rfl⟩ := hb <;> obtain ⟨y,rfl|rfl⟩ := hc
    · exact ⟨x*y,Or.inl (map_mul s _ _).symm⟩
    · obtain ⟨t,ht⟩ := inter x
      exact ⟨t*y,Or.inr (by rw [← mul_assoc,ht,mul_assoc,map_mul])⟩
    · exact ⟨x*y,Or.inr (by rw [mul_assoc,map_mul])⟩
    obtain ⟨t,ht⟩ := inter x
    obtain ⟨z,hz⟩ := square
    exact ⟨z*(t*y),Or.inl (by rw [mul_assoc,← mul_assoc (s x),ht,mul_assoc a (s t),
      ← mul_assoc,hz,map_mul,map_mul])⟩
  have uniq {b c : E} (hb : S b) (hc : S c) (e : p b = p c) : b = c := by
    obtain ⟨x,rfl|rfl⟩ := hb <;> obtain ⟨y,rfl|rfl⟩ := hc
    · exact congrArg s (inj e)
    · rw [map_mul] at e
      exact (sep x y e).elim
    · rw [map_mul] at e
      exact (sep y x e.symm).elim
    rw [map_mul,map_mul] at e
    exact congrArg (fun t => a * s t) (inj (mul_left_cancel e))
  have exists_lift (g : U) : ∃ b, S b ∧ p b = g.val := by
    obtain ⟨x,h|h⟩ := cover g
    · exact ⟨s x,⟨x,Or.inl rfl⟩,h.symm⟩
    exact ⟨a*s x,⟨x,Or.inr rfl⟩,(map_mul _ _ _).trans h.symm⟩
  choose l sl hl using exists_lift
  have m (x y : U) : l (x*y) = l x * l y :=
    uniq (sl _) (mul (sl x) (sl y)) (by rw [map_mul,hl,hl,hl,Subgroup.coe_mul])
  exact ⟨MonoidHom.mk' l m,hl⟩

end Extension
end
end ACSP.Hurwitz.Multiplier
