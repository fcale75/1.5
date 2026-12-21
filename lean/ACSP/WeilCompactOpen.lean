import ACSP.LocalWeilWild
import ACSP.LocalCyclotomicUnits

/-! # Compact open inertia and local compactness of the Weil group -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ



theorem realizes.cancel {g : G} {a b c : ℕ}
    (h : realizes p g (a+c) (b+c)) : realizes p g a b := by
  intro x hx
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos c)
  have small : ‖y‖ ≤ 1 := by
    by_contra! big
    rw [← hy,norm_pow] at hx
    exact (one_lt_pow₀ big (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).not_ge hx
  have near := h y small
  rw [add_comm b,pow_add,pow_mul,← map_pow,hy,add_comm a,pow_add,pow_mul,hy] at near
  exact near

theorem degree_zero (g : G) : (g,(1 : Multiplicative ℤ)) ∈ weil p ↔ g ∈ inertia ℚ_[p] := by
  refine ⟨?_,at_zero⟩
  rintro ⟨a,b,h,hg⟩
  change (0 : ℤ) = (a : ℤ) - b at h
  have eq : a = b := by omega
  subst a
  have e := realizes.cancel (a := 0) (b := 0) (c := b) (g := g) (by simpa using hg)
  intro x hx
  simpa only [pow_zero,pow_one] using e x hx

theorem weil_locallyCompact : LocallyCompactSpace (weil p) := by
  let u : inertia ℚ_[p] → weil p := fun g => ⟨(g.val,1),at_zero g.property⟩
  have cu : Continuous u := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have : CompactSpace (inertia ℚ_[p]) :=
    isCompact_iff_compactSpace.mp inertia_closed.isCompact
  apply (isCompact_range cu).locallyCompactSpace_of_mem_nhds_of_group (x := 1)
  have ct : Continuous (fun z : weil p => z.val.2) := continuous_snd.comp continuous_subtype_val
  filter_upwards [ct.continuousAt.preimage_mem_nhds
    (isOpen_discrete ({1} : Set (Multiplicative ℤ)) |>.mem_nhds (show (1 : weil p).val.2 ∈ _ from rfl))]
    with z hz
  change z.val.2 = 1 at hz
  have hg : z.val.1 ∈ inertia ℚ_[p] := (degree_zero _).mp (by rw [← hz]; exact z.property)
  exact ⟨⟨_,hg⟩,Subtype.ext (Prod.ext rfl hz.symm)⟩

end
end ACSP.LocalInertia
