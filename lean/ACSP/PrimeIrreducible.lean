import ACSP.PrimeCyclicField

/-! # Cyclotomic irreducibility over the cyclic auxiliary field -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section
namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

omit [NumberField F] in
theorem all_powers (E : IntermediateField F Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    {c : (ZMod p)ˣ} (gen : orderOf c = p-1)
    (act : ∃ g ∈ E.fixingSubgroup, hζ.autToPow F g = c) (a : (ZMod p)ˣ) :
    ∃ t : Gal(Ω/E), t ζ = ζ ^ a.val.val := by
  have top : Subgroup.zpowers c = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers,gen,Nat.card_eq_fintype_card,ZMod.card_units])
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (show a ∈ Subgroup.zpowers c from top.symm ▸ Subgroup.mem_top _)
  obtain ⟨g,hg,rfl⟩ := act
  let u : E.fixingSubgroup := ⟨g^n,E.fixingSubgroup.zpow_mem hg n⟩
  refine ⟨E.fixingSubgroupEquiv u,?_⟩
  rw [← map_zpow,hζ.autToPow_spec F (g^n)]
  rfl

omit [NumberField F] in
theorem irreducible (E : IntermediateField F Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    {c : (ZMod p)ˣ} (gen : orderOf c = p-1)
    (act : ∃ g ∈ E.fixingSubgroup, hζ.autToPow F g = c) :
    Irreducible (Polynomial.cyclotomic p E) := by
  have int : IsIntegral E ζ := (Algebra.IsIntegral.isIntegral (R := F) ζ).tower_top
  have root : aeval ζ (Polynomial.cyclotomic p E) = 0 := by
    rw [aeval_def,← eval_map,map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic hp.out.pos hζ
  have deg : (Polynomial.cyclotomic p E).natDegree ≤ (minpoly E ζ).natDegree := by
    let m := minpoly E ζ
    have zero (a : (ZMod p)ˣ) : ζ^a.val.val ∈ m.rootSet Ω := by
      obtain ⟨t,ht⟩ := all_powers E hζ gen act a
      apply mem_rootSet.mpr
      refine ⟨minpoly.ne_zero int,?_⟩
      rw [← ht,aeval_algHom_apply,minpoly.aeval,map_zero]
    have card := Nat.card_le_card_of_injective (fun a => (⟨_,zero a⟩ : m.rootSet Ω))
      (fun a b h => Units.ext (ZMod.val_injective p
        (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrArg Subtype.val h))))
    rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,ZMod.card_units] at card
    rw [natDegree_cyclotomic,Nat.totient_prime hp.out]
    exact card.trans (ncard_rootSet_le _ _)
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) (Polynomial.cyclotomic.monic p E)
    (minpoly.dvd E ζ root) deg]
  exact minpoly.irreducible int

end Progression
end
end ACSP.FiniteIdeles
