import ACSP.DiscreteInertiaFixed

/-! # The break of a discrete two-dimensional parameter of conductor greater than two

Take the first index at which the lower group acts trivially. Every
preceding term in the Swan sum has codimension two, as does the tame
term, even when the monodromy is nonzero. -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix LocalInertia Hermitian
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

namespace LocalOperators
variable {P : LocalOperators v}

set_option maxHeartbeats 1600000 in
theorem artin.lastBreak {j : ℕ} (h : P.artin (2+j)) (pos : 0 < j)
    (law : P.intertwines) (irr : P.indecomposable) :
    WildUpperBreak (P.inertial.comp (Subgroup.inclusion wild_inertia)) ((j:ℚ)/2) := by
  classical
  obtain ⟨s,E,u,m,fin,gal,mem,up,lt,mx,kill,stop,ord,sum,eq⟩ := h
  let quiet (i : ℕ) := ∀ g : inertia (K), g.val ∈ lowerWild E u i → P.inertial g = 1
  have last : quiet m := fun g hg => kill _ hg.1 (stop g.val hg)
  have ex : ∃ i, quiet i := ⟨m,last⟩
  let b := Nat.find ex
  have le : b ≤ m := Nat.find_min' ex last
  have endAt : quiet b := Nat.find_spec ex
  have active (i : ℕ) (ib : i < b) :
      ∃ g : inertia (K), g.val ∈ lowerWild E u i ∧ P.inertial g ≠ 1 := by
    have hn : ¬ quiet i := Nat.find_min ex ib
    unfold quiet at hn
    push Not at hn
    exact hn
  have mass : restrictions E (inertia (K)) * s = lowerMass E u b * 2 := by
    rw [sum,lowerMass,Finset.sum_mul]
    refine Eq.trans (Finset.sum_subset (Finset.range_mono le) ?_).symm ?_
    · intro i _ hi
      have bi := not_lt.mp (mt Finset.mem_range.mpr hi)
      have full : P.columns (lowerWild E u i) False = ⊤ := by
        refine eq_top_iff.mpr fun x _ => ⟨fun g hg => ?_,fun nope => nope.elim⟩
        rw [endAt g (lower_decreasing lt bi hg),Units.val_one,one_mulVec]
      rw [full,finrank_top,Module.finrank_pi,Fintype.card_fin,tsub_self,mul_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [P.lower_no_fixed E u i law irr (active i (Finset.mem_range.mp hi)),finrank_bot,tsub_zero]
  have bp : 0 < b := by
    by_contra! z
    have nz := Nat.mul_pos ord (show 0 < s by omega)
    rw [mass,lowerMass,show b = 0 by omega] at nz
    simp at nz
  have zero : P.columns (inertia (K)) True = ⊥ := by
    apply bot_unique
    intro x hx
    have fix : x ∈ P.columns (lowerWild E u 0) False :=
      ⟨fun g _ => hx.1 g g.property,fun nope => nope.elim⟩
    rwa [P.lower_no_fixed E u 0 law irr (active 0 bp)] at fix
  rw [zero,finrank_bot,tsub_zero] at eq
  have js : j = s := Nat.add_left_cancel eq
  obtain ⟨g,hg,move⟩ := active (b-1) (by omega)
  refine ⟨E,u,b,fin,gal,mem,up,lt,mx,fun w => kill w.val w.property,bp,
    ⟨⟨g.val,hg.1⟩,hg,move⟩,fun w hw => endAt _ hw,?_⟩
  rw [js,div_eq_div_iff (by norm_num : (2:ℚ) ≠ 0)
    (by exact_mod_cast ord.ne' : (restrictions E (inertia (K)) : ℚ) ≠ 0),mul_comm]
  exact_mod_cast mass

end LocalOperators
end
end ACSP.LocalGroups
