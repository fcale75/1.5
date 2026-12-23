import ACSP.HurwitzSplittingLifts

/-!
# Transfer of a splitting from a subgroup of odd index

Choose one lift of each coset representative. For each coset the
subgroup splitting determines a lift of g carrying that representative
to the prescribed lift of its translate, up to the subgroup splitting.
Summing the translation coordinates gives a primitive on the full group.
-/
namespace ACSP.Hurwitz.Inflation
open ProductCohomology Module
noncomputable section

variable {G L P F k : Type} [Group G] [Group L] [Group P] [Field F] [Field k]

variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (β : G → G → V) (U : Subgroup G) (d : U → V)

def factor (g : G) (x : G ⧸ U) : U :=
  ⟨(g • x).out⁻¹ * (g * x.out),QuotientGroup.eq.mp (by
    rw [QuotientGroup.out_eq']
    exact congrArg (fun t : G ⧸ U => g • t) (QuotientGroup.out_eq' x).symm)⟩

theorem factor_eq (g : G) (x : G ⧸ U) :
    (g • x).out * (factor U g x).val = g * x.out := mul_inv_cancel_left _ _

theorem factor_mul (g h : G) (x : G ⧸ U) :
    factor U (g*h) x = factor U g (h • x) * factor U h x := by
  apply Subtype.ext
  apply mul_left_cancel (a := ((g*h) • x).out)
  rw [factor_eq,mul_smul,Subgroup.coe_mul,← mul_assoc,factor_eq,mul_assoc,mul_assoc,factor_eq]

def translate (g : G) (x : G ⧸ U) : V :=
  product ρ β (g • x).out (factor U g x).val 0 (d (factor U g x)) + β g x.out

theorem translate_eq (g : G) (x : G ⧸ U) :
    product ρ β g x.out (translate ρ β U d g x) 0 =
    product ρ β (g • x).out (factor U g x).val 0 (d (factor U g x)) := by
  rw [product,translate,map_zero,add_zero,add_sub_cancel_right]

theorem translate_mul (coc : Two ρ β)
    (split : ∀ a b, β a.val b.val = boundary (ρ.comp U.subtype) d a b)
    (g h : G) (x : G ⧸ U) :
    product ρ β g h (translate ρ β U d g (h • x)) (translate ρ β U d h x) =
      translate ρ β U d (g*h) x := by
  have step (a b : U) : product ρ β a.val b.val (d a) (d b) = d (a*b) := by
    rw [product,split,boundary,MonoidHom.comp_apply]
    change d a + ρ a.val (d b) - (d a + ρ a.val (d b) - d (a*b)) = _
    abel
  suffices inj : Function.Injective (fun v => product ρ β (g*h) x.out v 0) by
    apply inj
    dsimp only
    rw [associative ρ β coc,translate_eq,← factor_eq U h x,← associative ρ β coc,
      translate_eq,← factor_eq U g (h • x),associative ρ β coc,step,translate_eq,
      factor_mul,mul_smul,Subgroup.coe_mul]
  intro v w e
  exact add_right_cancel (sub_left_inj.mp e)

theorem transfer [CharP k 2] [Finite G] (odd : Odd U.index) (coc : Two ρ β)
    (S : Submodule k V) (stable : ∀ g x, x ∈ S → ρ g x ∈ S)
    (mem : ∀ x y, β x y ∈ S) (md : ∀ a, d a ∈ S)
    (split : ∀ a b, β a.val b.val = boundary (ρ.comp U.subtype) d a b) :
    ∃ c : G → V, (∀ g, c g ∈ S) ∧ ∀ g h, β g h = boundary ρ c g h := by
  let : Fintype (G ⧸ U) := Fintype.ofFinite _
  let c (g : G) := ∑ x : G ⧸ U, translate ρ β U d g x
  refine ⟨c,?_,?_⟩
  · intro g
    apply S.sum_mem
    intro x _
    exact S.add_mem (S.sub_mem (S.add_mem S.zero_mem (stable _ _ (md _))) (mem _ _)) (mem _ _)
  intro g h
  have perm : (∑ x : G ⧸ U, translate ρ β U d g (h • x)) = c g :=
    Equiv.sum_comp (MulAction.toPerm h) _
  have val : (Fintype.card (G ⧸ U) : k) = 1 := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at odd
    obtain ⟨m,hm⟩ := odd
    rw [hm,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,zero_mul,zero_add,Nat.cast_one]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset (G ⧸ U)) = Finset.univ)
    (fun x _ => translate_mul ρ β U d coc split g h x)
  simp only [product,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,← map_sum,perm,← Nat.cast_smul_eq_nsmul k,val,one_smul] at eq
  change c g + ρ g (c h) - β g h = c (g*h) at eq
  rw [boundary,← eq]
  abel

end
end ACSP.Hurwitz.Inflation
