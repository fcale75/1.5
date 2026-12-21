import ACSP.LocalWeilGroup

/-! # Wild inertia inside the Weil group -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ


theorem wild_normal {L : Type} [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] : (wild L).Normal := by
  constructor
  intro g hg h x hx
  change ‖h (g (h.symm x)) - x‖ < ‖x‖
  have lt := hg (h.symm x) ((map_ne_zero_iff _ h.symm.injective).mpr hx)
  rw [← norm_act h (g (h.symm x) - h.symm x),map_sub,AlgEquiv.apply_symm_apply,norm_act] at lt
  exact lt

def weilWild (p : ℕ) [Fact p.Prime] : Subgroup (weil p) :=
  ((wild ℚ_[p]).prod (⊥ : Subgroup (Multiplicative ℤ))).comap (weil p).subtype

theorem weil_normal : (weilWild p).Normal := by
  have : (wild ℚ_[p]).Normal := wild_normal
  exact Subgroup.normal_comap _

theorem at_zero {g : G} (hg : g ∈ inertia ℚ_[p]) :
    (g,(1 : Multiplicative ℤ)) ∈ weil p := by
  refine ⟨0,0,by simp,?_⟩
  intro x hx
  simp only [pow_zero,pow_one]
  exact hg x hx

theorem wild_inertia {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] : wild K ≤ inertia K := by
  intro g hg x hx
  by_cases e : x = 0
  · rw [e,map_zero,sub_self,norm_zero]
    exact zero_lt_one
  exact (hg x e).trans_le hx

def toWeil (p : ℕ) [Fact p.Prime] : wild ℚ_[p] →* weilWild p where
  toFun g := ⟨⟨(g.val,1),at_zero (wild_inertia g.property)⟩,g.property,Subgroup.one_mem _⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul _).symm))

theorem toWeil_continuous : Continuous (toWeil p) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _ |>.subtype_mk _

theorem toWeil_onto : Function.Surjective (toWeil p) := by
  intro x
  have e : x.val.val.2 = 1 := x.property.2
  exact ⟨⟨x.val.val.1,x.property.1⟩,Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩

theorem weil_compact : CompactSpace (weilWild p) := by
  have : CompactSpace (wild ℚ_[p]) := isCompact_iff_compactSpace.mp wild_closed.isCompact
  exact toWeil_onto.compactSpace toWeil_continuous

theorem weil_powers (H : OpenNormalSubgroup (weilWild p)) :
    ∃ a : ℕ, H.toOpenSubgroup.toSubgroup.index = p ^ a := by
  let U := H.toOpenSubgroup.toSubgroup
  have : U.Normal := H.isNormal'
  let M : OpenNormalSubgroup (wild ℚ_[p]) :=
    ⟨⟨U.comap (toWeil p),H.toOpenSubgroup.isOpen.preimage toWeil_continuous⟩,
      Subgroup.normal_comap _⟩
  have eq := Subgroup.map_id (wild ℚ_[p])
  have hp : p.Prime := Fact.out
  have unit (n : ℕ) (hn : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hn)
  rw [← U.index_comap_of_surjective (toWeil_onto (p := p))]
  have h := wild_index (MonoidHom.id G) continuous_id hp unit
  rw [eq] at h
  exact h M

end
end ACSP.LocalInertia
