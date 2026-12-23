import ACSP.HurwitzOddTransfer

/-!
# The evaluation cocycle on the full group

Subtract a coboundary of an even vector to kill the restriction
to the product of the three plane factors. The result vanishes on
the signed swap too. Averaging over cosets gives a primitive in S.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable [CharP k 2] [Finite G]

theorem average {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (U : Subgroup G) (odd : Odd U.index)
    (f : G → V) (h : One ρ f) (zero : ∀ x : U, f x.val = 0)
    (S : Submodule k V) (mem : ∀ x, f x ∈ S) :
    ∃ v ∈ S, ∀ g, f g = diff ρ g v := by
  let : Fintype (G ⧸ U) := Fintype.ofFinite _
  let v := ∑ x : G ⧸ U, f x.out
  refine ⟨-v,S.neg_mem (S.sum_mem (fun _ _ => mem _)),?_⟩
  intro g
  have t (x : G ⧸ U) : f (g • x).out = f g + ρ g (f x.out) := by
    have e := h (g • x).out (factor U g x).val
    rw [factor_eq,h g,zero,map_zero,add_zero] at e
    exact e.symm
  have perm : (∑ x : G ⧸ U, f (g • x).out) = v :=
    Equiv.sum_comp (MulAction.toPerm g) (fun x : G ⧸ U => f x.out)
  have val : (Fintype.card (G ⧸ U) : k) = 1 := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at odd
    obtain ⟨m,hm⟩ := odd
    rw [hm,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
  simp only [t,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k,val,one_smul,← map_sum] at perm
  change f g + ρ g v = v at perm
  rw [diff,map_neg,neg_sub_neg]
  exact eq_sub_of_add_eq perm

variable (ρ : G →* Functions F k ≃ₗ[k] Functions F k) (ι : L →* G)
    {z₁ z₂ : L} (swap : Swap ρ ι z₁ z₂) (U : Subgroup G)
    (cover : ∀ g : U, ∃ x : L, g.val = ι x ∨ g.val = swap.a * ι x)
    (odd : Odd U.index)
    (norm : ∀ g v, symmetrize F k (ρ g v) = ρ g (symmetrize F k v))
    (origin : ∀ g v, symmetrize F k v = 0 → ρ g v 0 = v 0)
    (free : NoFixed (ρ.comp ι)) (one : FirstZero (ρ.comp ι))

include cover odd norm origin free one in
theorem global_primitive (f : G → Functions F k) (h : One ρ f) (mem : ∀ x, f x ∈ S F k) :
    ∃ v, symmetrize F k v = 0 ∧ ∀ g, f g = diff ρ g v := by
  have hl : One (ρ.comp ι) (f ∘ ι) := by
    intro x y
    simp only [Function.comp_apply,map_mul,MonoidHom.comp_apply]
    exact h _ _
  obtain ⟨v,ev,hv⟩ := even_primitive _ (fun g => norm (ι g)) free one _ hl (fun g => mem _)
  let u (g : G) := f g - diff ρ g v
  have hu : One ρ u := by
    intro x y
    simp only [u,h x y,diff,map_mul,LinearEquiv.mul_apply,map_sub]
    abel
  have zero (x : L) : u (ι x) = 0 := sub_eq_zero.mpr (hv x)
  have fixed : u swap.a = 0 := by
    apply free
    intro g
    have e := hu swap.a (ι (swap.σ g))
    rw [swap.conjugate,hu _ _,zero,zero,map_zero,zero_add,add_zero] at e
    exact e
  have small (x : U) : u x.val = 0 := by
    obtain ⟨y,eq|eq⟩ := cover x
    · rw [eq,zero]
    rw [eq,hu _ _,zero,fixed,map_zero,add_zero]
  have mu (x : G) : u x ∈ S F k := by
    refine (S F k).sub_mem (mem x) ⟨?_,(norm_zero _).mp ?_⟩
    · rw [diff,Pi.sub_apply,origin _ _ ev,sub_self]
    rw [diff,map_sub,norm,ev,map_zero,sub_self]
  obtain ⟨w,mw,hw⟩ := average ρ U odd u hu small _ mu
  refine ⟨w+v,by rw [map_add,(norm_zero _).mpr mw.2,ev,add_zero],?_⟩
  intro g
  have e := sub_eq_iff_eq_add.mp (show f g - diff ρ g v = _ from hw g)
  rw [e]
  unfold diff
  rw [map_add,sub_add_sub_comm]

end
end ACSP.Hurwitz.Inflation
