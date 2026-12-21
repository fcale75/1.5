import ACSP.InertiaPolynomial

/-! # Integral elements of a fixed field distinguishing different residue actions -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)

attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
open Polynomial


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem coeff_fixed (S : Finset Ω) (g : G) (perm : ∀ a, a ∈ S ↔ g a ∈ S) (i : ℕ) :
    g ((∏ a ∈ S, (X - C a)).coeff i) = (∏ a ∈ S, (X - C a)).coeff i := by
  have eq : Polynomial.map g.toRingEquiv.toRingHom (∏ a ∈ S, (X - C a)) =
      ∏ a ∈ S, (X - C a) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_bij (fun a _ => g a) (fun a ha => (perm a).mp ha)
      (fun _ _ _ _ h => g.injective h) ?_ ?_
    · intro b hb
      exact ⟨g.symm b,(perm _).mpr (by rwa [AlgEquiv.apply_symm_apply]),
        g.apply_symm_apply _⟩
    · intro a _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      rfl
  have h := congrArg (fun p => p.coeff i) eq
  rw [coeff_map] at h
  exact h

theorem separate [CharZero K] (S : Set Ω) (bound : ∀ a ∈ S, ‖a‖ ≤ 1)
    {g : G} (out : g ∉ fixing S) :
    ∃ b : Ω, ‖b‖ ≤ 1 ∧ (∀ h ∈ fixing S, h b = b) ∧ 1 ≤ ‖g b - b‖ := by
  change ¬ ∀ x ∈ S, ‖g x - x‖ < 1 at out
  push Not at out
  obtain ⟨x,hx,hg⟩ := out
  have fin : (Set.range fun h : fixing S => h.val x).Finite := by
    have lc : IsLocallyConstant (fun h : G => h x) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr (fun h => near_action h x)
    exact lc.range_finite.subset (by rintro _ ⟨h,rfl⟩; exact ⟨h.val,rfl⟩)
  let T := fin.toFinset
  have mem (z : Ω) : z ∈ T ↔ ∃ h ∈ fixing S, h x = z := by
    rw [show T = fin.toFinset from rfl,fin.mem_toFinset]
    exact ⟨fun ⟨h,he⟩ => ⟨h.val,h.property,he⟩,fun ⟨h,hh,he⟩ => ⟨⟨h,hh⟩,he⟩⟩
  have sep (z : Ω) (hz : z ∈ T) : 1 ≤ ‖g x - z‖ := by
    obtain ⟨h,hh,rfl⟩ := (mem _).mp hz
    by_contra! lt
    rw [← sub_add_sub_cancel (g x) (h x) x] at hg
    exact hg.not_gt ((norm_add_le_max _ _).trans_lt (max_lt lt (hh x hx)))
  obtain ⟨i,hi⟩ := coeff_separates T ((mem _).mpr ⟨1,Subgroup.one_mem _,rfl⟩)
    g sep (bound x hx)
  refine ⟨_,coeff_integral T ?_ i,fun h hh => coeff_fixed T h ?_ i,hi⟩
  · intro z hz
    obtain ⟨h,_,rfl⟩ := (mem _).mp hz
    rw [norm_act]
    exact bound x hx
  · intro z
    rw [mem,mem]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨h*k,Subgroup.mul_mem _ hh hk,rfl⟩
    · rintro ⟨k,hk,e⟩
      exact ⟨h⁻¹*k,Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hk,h.symm_apply_eq.mpr e⟩

end
end ACSP.LocalInertia
