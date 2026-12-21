import ACSP.CompletionNormIndex

/-! # Factoring the global norm over a decomposition subgroup -/
namespace ACSP.LocalIndex
open scoped Classical
noncomputable section

theorem coset_bijective {G : Type} [Group G] [Finite G] (D : Subgroup G) :
    Function.Bijective (fun z : D × (G ⧸ D) => z.1.val * z.2.out⁻¹) := by
  let := Fintype.ofFinite G
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,Fintype.card_congr ((Equiv.prodComm _ _).trans
    Subgroup.groupEquivQuotientProdSubgroup.symm)⟩
  intro g
  let q := (QuotientGroup.mk g⁻¹ : G ⧸ D)
  have h : g * q.out ∈ D := by
    simpa only [inv_inv] using (QuotientGroup.eq.mp
      (show (QuotientGroup.mk g⁻¹ : G ⧸ D) = QuotientGroup.mk q.out from
        (QuotientGroup.out_eq' q).symm))
  exact ⟨(⟨_,h⟩,q),mul_inv_cancel_right g q.out⟩

variable {E L K M : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]

theorem coset_product (D : Subgroup Gal(L/E)) (a : Lˣ) :
    ∃ b : Lˣ, algebraMap E L (Algebra.norm E a.val) = ∏ g : D, g.val b.val := by
  let Q := Gal(L/E) ⧸ D
  let := Fintype.ofFinite Q
  let r : Q → Gal(L/E) := fun q => q.out⁻¹
  let b : L := ∏ q : Q, (r q) a.val
  have ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun q _ => ((r q).map_ne_zero_iff).mpr a.ne_zero
  refine ⟨Units.mk0 b ne,?_⟩
  let e := Equiv.ofBijective _ (coset_bijective D)
  rw [Algebra.norm_eq_prod_automorphisms,← e.prod_comp (fun g : Gal(L/E) => g a.val),
    Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro g _
  change _ = g.val (∏ q : Q, (r q) a.val)
  rw [map_prod]
  rfl

theorem norm_map (i : E →+* K) (j : L →+* M)
    (base : ∀ x, j (algebraMap E L x) = algebraMap K M (i x))
    (D : Subgroup Gal(L/E)) (e : Gal(M/K) ≃ D)
    (act : ∀ g x, j ((e g).val x) = g (j x)) (a : Lˣ) :
    Units.map i (Units.map (Algebra.norm E) a) ∈ (Units.map (Algebra.norm K (S := M))).range := by
  obtain ⟨b,hb⟩ := coset_product D a
  refine ⟨Units.map j b,Units.ext ((algebraMap K M).injective ?_)⟩
  change algebraMap K M (Algebra.norm K (j b.val)) = algebraMap K M (i (Algebra.norm E a.val))
  rw [Algebra.norm_eq_prod_automorphisms,← base,hb,map_prod]
  exact Fintype.prod_equiv e _ _ fun g => (act g b.val).symm

end
end ACSP.LocalIndex
