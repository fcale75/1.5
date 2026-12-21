import ACSP.LocalTameRatio
import Mathlib.NumberTheory.Padics.Hensel

/-! # Every principal unit occurs on wild inertia -/
namespace ACSP.LocalInertia
open Filter Topology IsUltrametricDist FiniteIdeles
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure ℚ_[p]
local notation "G" => Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])
local notation "D" => G × Multiplicative ℤ

open Polynomial in
theorem principal_root {u : ℤ_[p]ˣ} (hu : ‖u.val-1‖ < 1) (m : ℕ) (hm : ¬ p ∣ m) :
    ∃ b : ℤ_[p]ˣ, b^m = u := by
  let f : Polynomial ℤ_[p] := X ^ m - C u.val
  have size : ‖aeval (1 : ℤ_[p]) f.derivative‖ = 1 := by
    have unit : ‖(m : ℤ_[p])‖ = 1 := by
      rw [PadicInt.norm_def,PadicInt.coe_natCast]
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm)
    simpa [f,derivative_X_pow] using unit
  have small : ‖aeval (1 : ℤ_[p]) f‖ < ‖aeval (1 : ℤ_[p]) f.derivative‖ ^ 2 := by
    rw [size,one_pow]
    simpa [f] using (norm_sub_rev u.val 1 ▸ hu : ‖(1:ℤ_[p])-u.val‖ < 1)
  obtain ⟨b,hb,_⟩ := hensels_lemma small
  have e : b^m = u.val := sub_eq_zero.mp (by simpa [f] using hb)
  have nz : m ≠ 0 := fun z => hm (z.symm ▸ dvd_zero _)
  have unit := (isUnit_pow_iff nz).mp (e.symm ▸ u.isUnit : IsUnit (b^m))
  exact ⟨unit.unit,Units.ext (by rw [Units.val_pow_eq_pow_val,IsUnit.unit_spec,e])⟩

theorem wild_units (u : ℤ_[p]ˣ) (hu : ‖u.val-1‖ < 1) :
    ∃ g ∈ wild ℚ_[p], χ p g = u := by
  let T := {g : G | g ∈ inertia ℚ_[p] ∧ χ p g = u}
  let S := fun x : Ω => {g : G | x ≠ 0 → ‖g x - x‖ < ‖x‖}
  have cp : IsCompact T :=
    (inertia_closed.inter (isClosed_eq χ_continuous continuous_const)).isCompact
  have closed (x : Ω) : IsClosed (S x) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    filter_upwards [near_action g x] with h he
    intro hh
    exact hg fun hx => he ▸ (show ‖h x - x‖ < ‖x‖ from hh hx)
  have finite (s : Finset Ω) : (T ∩ ⋂ x ∈ s, S x).Nonempty := by
    obtain ⟨m,hm,h⟩ := finite_period s
    obtain ⟨b,hb⟩ := principal_root hu m hm
    obtain ⟨g,hg,e⟩ := χ_onto b
    exact ⟨g^m,⟨Subgroup.pow_mem _ hg _,by rw [map_pow,e,hb]⟩,
      Set.mem_iInter₂.mpr (h g hg)⟩
  obtain ⟨g,⟨_,e⟩,h⟩ := cp.inter_iInter_nonempty S closed finite
  exact ⟨g,fun x => Set.mem_iInter.mp h x,e⟩
end
end ACSP.LocalInertia
