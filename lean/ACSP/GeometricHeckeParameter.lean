import ACSP.ParabolicWildCenter
import ACSP.HeckeLiftParameter

/-! # An explicit geometric parameter at the level of a fixed vector

Start with unnormalized induction from χ. The actual torus character
is χ divided by the half modulus. Under geometric reciprocity its
parameter is the inverse of the arithmetic parameter. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil
open scoped Matrix
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "G" => GroupAt ℚ_[t] I
local notation "W" => weil t

open CosetInduction Generation Ball
attribute [local instance] ParabolicCenter.ringZ
variable [Fintype I] [Nonempty I]

theorem normalized_parameter_regular (q : kˣ) (tk : (t:k) ≠ 0)
    (χ : (T) →* kˣ) (lc : IsLocallyConstant χ) (m : ℕ)
    (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m)) :
    let η := normalized 1 (inverseHalf q) χ
    GenericRegular η ∧ WeilRegular (torusParameter η⁻¹) := by
  intro η
  have sm : IsLocallyConstant η := normalized_smooth _ _ lc
  have ls := torusParameter_smooth sm
  have sep (i : I) : ∃ w ∈ weilWild t, Function.Injective ((torusParameter η w).2 i) := by
    obtain ⟨w,hw,h⟩ := separates_inertia χ lc m dist i
    have e : torusParameter η w = torusParameter χ w :=
      diagonal_injective (normalized_inertia _ _ _ _ hw.2)
    exact ⟨w,hw,by rw [e]; exact h⟩
  have reg := regular_of_separation tk _ ls sep
  exact ⟨⟨sm,ls,reg.regular η (fun _ _ _ _ => rfl),reg.generic⟩,reg.inverse⟩

variable {V : Type} [AddCommGroup V] [Module k V]
    {σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {y : V}

set_option maxHeartbeats 1500000 in
theorem ParabolicCenter.lift (F : Type) [Field F] [Finite F] [Algebra F k]
    [Algebra.IsAlgebraic F k] (P : ParabolicCenter t I k)
    (tk : (t:k) ≠ 0) (sm : Smooth σ)
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ)
    (dist : DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m)) :
    let q := Units.mk0 (t:k) tk
    let η := normalized 1 (inverseHalf q) A.χ
    GenericRegular η ∧ WeilRegular (torusParameter η⁻¹) ∧
    (Set.range (toralImage η⁻¹)).Finite ∧
    ∀ j, ∀ f : ∀ g ∈ fullLevel t I j, σ g y = y,
      ∃ n : Ideal (Subring.center (hecke (fullLevel t I j) k)), n.IsMaximal ∧
        n.comap (heckeCenterMap j P.center) = RingHom.ker (P.eval (toralImage η⁻¹)) ∧
        vectorIdeal j σ f ≤ n := by
  intro q η
  obtain ⟨gen,reg⟩ := normalized_parameter_regular q tk A.χ A.lc m dist
  refine ⟨gen,reg,finite_weil_torus F reg.smooth,fun j f => ?_⟩
  obtain ⟨g,_,ne⟩ := A.witness
  have ny : y ≠ 0 := fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)
  apply Ball.lift_character j f P.center sm ny _ (evaluation_maximal F _)
  intro z
  have h := P.embedded σ sm q rfl η gen.1 (normalize_embedding sm A q) z y
  rw [ParabolicCenter.arithmetic,dual_toral] at h
  exact h

end
end ACSP.Picard.Sim
