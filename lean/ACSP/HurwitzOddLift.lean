import ACSP.HurwitzOddBalance

/-! # Lifting homomorphisms from a subgroup of odd index -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]

namespace Extension
variable {p : E →* G} (X : Extension p k)

include X in
theorem odd_index [Finite L] (f : L →* G) (U : Subgroup L) (odd : Odd U.index)
    (h : Lifts p (f.comp U.subtype)) : Lifts p f := by
  let : Fintype (L ⧸ U) := Fintype.ofFinite _
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at odd
  obtain ⟨s,hs⟩ := h
  choose b hb using fun x : L ⧸ U => X.sur (f x.out)
  let a (g : L) (x : L ⧸ U) := b (g • x) * s (factor U g x) * (b x)⁻¹
  have over (g : L) (x : L ⧸ U) : p (a g x) = f g := by
    simp only [a,map_mul,map_inv,hb,hs,MonoidHom.comp_apply,Subgroup.subtype_apply]
    rw [← map_mul,factor_eq,map_mul,mul_inv_cancel_right]
  have prod (g l : L) (x : L ⧸ U) : a (g*l) x = a g (l • x) * a l x := by
    simp only [a,mul_smul,factor_mul,map_mul]
    group
  choose t ht bal using fun g => X.balance odd (a g) (over g)
  refine ⟨MonoidHom.mk' t ?_,ht⟩
  intro g l
  exact X.balance_unique odd (by rw [map_mul,ht,ht,ht,map_mul]) (bal (g*l))
    (X.balance_mul (MulAction.toPerm l) (prod g l) (bal g) (bal l))

include X in
theorem odd_image [Finite L] (f : L →* G) {A : Type} [Group A]
    (i : A →* L) (inj : Function.Injective i) (odd : Odd i.range.index)
    (h : Lifts p (f.comp i)) : Lifts p f := by
  obtain ⟨s,hs⟩ := h
  let e := MulEquiv.ofBijective i.rangeRestrict ⟨fun _ _ e => inj (congrArg Subtype.val e),
    i.rangeRestrict_surjective⟩
  apply X.odd_index f i.range odd
  refine ⟨s.comp e.symm.toMonoidHom,fun x => ?_⟩
  change p (s (e.symm x)) = f x.val
  rw [hs]
  exact congrArg f (congrArg Subtype.val (e.apply_symm_apply x))

end Extension
end
end ACSP.Hurwitz.Multiplier
