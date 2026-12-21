import ACSP.QuadraticSwap

/-! # Degree of the fixed field of a nontrivial interchange character -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F : Type} [Field F] [NumberField F] {ε : Quadratic (Galois F)}
    {C : FrobeniusPlaces F} {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "E" => IntermediateField.fixedField ε.ker
local notation "K" => v.adicCompletion F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)


namespace Quadratic

theorem degree (lc : IsLocallyConstant ε) {g : Galois F} (outside : ε g ≠ 1) :
    Module.finrank F (E) = 2 := by
  let H : ClosedSubgroup (Galois F) := ⟨ε.ker,lc.isClosed_fiber 1⟩
  have eq : (E).fixingSubgroup = ε.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have surj : Function.Surjective ε := by
    intro a
    by_cases h : a = 1
    · exact ⟨1,(map_one ε).trans h.symm⟩
    exact ⟨g,quadratic_eq outside h⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,eq,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr surj,Subgroup.card_top]
  exact (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2)).trans
    (by rw [Nat.card_eq_fintype_card,ZMod.card])

end Quadratic
end
end ACSP.TwoLines
