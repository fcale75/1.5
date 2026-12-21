import ACSP.ResidualConductor

/-! # A common finite quotient for comparing the lower ramification terms -/
namespace ACSP.LocalInertia
open Matrix IsUltrametricDist
attribute [local instance] closureNorm ultra
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
variable (E : IntermediateField K (AlgebraicClosure K)) (u : AlgebraicClosure K) (i : ℕ)

def lowerSubgroup : Subgroup (wild K) where
  carrier := {g | g.val ∈ lowerWild E u i}
  one_mem' := ⟨(wild K).one_mem,fun x _ _ => by simp⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨(g*h).property,fun x hx small => ?_⟩
    change ‖g.val (h.val x) - x‖ ≤ _
    rw [← sub_add_sub_cancel (g.val (h.val x)) (g.val x) x,← map_sub]
    apply (norm_add_le_max _ _).trans
    rw [norm_act]
    exact max_le (hh.2 x hx small) (hg.2 x hx small)
  inv_mem' := by
    intro g hg
    refine ⟨(g⁻¹ : wild K).property,fun x hx small => ?_⟩
    rw [← norm_act g.val,map_sub]
    change ‖g.val (g.val⁻¹ x) - g.val x‖ ≤ _
    rw [← AlgEquiv.mul_apply,mul_inv_cancel]
    change ‖x-g.val x‖ ≤ _
    rw [norm_sub_rev]
    exact hg.2 x hx small

variable [FiniteDimensional K E] [IsGalois K E]

def lowerRestriction : lowerSubgroup E u i →* Gal(E/K) :=
  (AlgEquiv.restrictNormalHom E).comp ((wild K).subtype.comp (lowerSubgroup E u i).subtype)

omit [FiniteDimensional K E] in
theorem lowerRestriction_ker (g : lowerSubgroup E u i) :
    g ∈ (lowerRestriction E u i).ker ↔ ∀ x ∈ E, g.val.val x = x := by
  rw [MonoidHom.mem_ker]
  change AlgEquiv.restrictNormalHom E g.val.val = 1 ↔ _
  constructor
  · intro e x hx
    exact (g.val.val.restrictNormal_commutes E (⟨x,hx⟩ : E)).symm.trans
      (congrArg (fun a : Gal(E/K) => (a ⟨x,hx⟩).val) e)
  intro h
  ext x
  exact (g.val.val.restrictNormal_commutes E x).trans (h _ x.property)

theorem lower_order [CharZero K] {p : ℕ} (prime : p.Prime) (odd : Odd p)
    (unit : ∀ n : ℕ, ¬ p ∣ n → ‖(n:K)‖ = 1) :
    Odd (Nat.card (lowerRestriction E u i).range) := by
  have : Fact p.Prime := ⟨prime⟩
  have hp : IsPGroup p (lowerRestriction E u i).range := by
    intro g
    obtain ⟨x,rfl⟩ := (lowerRestriction E u i).rangeRestrict_surjective g
    have op := (InfiniteGalois.isOpen_iff_finite E).mpr
      (inferInstance : FiniteDimensional K E)
    obtain ⟨a,ha⟩ := wild_power x.val.property prime unit _ (op.mem_nhds E.fixingSubgroup.one_mem)
    refine ⟨a,?_⟩
    rw [← _root_.map_pow]
    apply Subtype.ext
    exact (lowerRestriction_ker E u i _).mpr ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ha)
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
  rw [hn]
  exact odd.pow

end
end ACSP.LocalInertia
