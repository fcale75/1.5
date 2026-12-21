import ACSP.InertialDiagonal
import ACSP.UnramifiedDegree
import ACSP.RegularToralParameter

/-! # Recovering the split parameter up to unramified characters

No value at Frobenius is specified. In each linear factor the chosen
principal unit lifts to wild inertia and separates the three lines. -/
namespace ACSP.Picard.Sim
open LocalInertia
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Field k]
local notation "W" => weil t
local notation "T" => Torus ℚ_[t] I

theorem separates_inertia (χ : (T) →* kˣ) (lc : IsLocallyConstant χ)
    (m : ℕ) (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m)) (i : I) :
    ∃ w ∈ weilWild t, Function.Injective ((torusParameter χ w).2 i) := by
  obtain ⟨w,hw,c,h⟩ := ((splitParameter 1).reciprocity m χ lc).2 i
  refine ⟨w,hw,fun j l e => ?_⟩
  by_contra ne
  apply dist i j l ne
  apply mul_left_cancel (a := c)
  rw [← h,← h]
  exact congrArg (fun a => unramifiedTwist t (1 : kˣ) w * a) e

def multiplierCharacter (ψ : (W) →* Torus k I) : (W) →* kˣ :=
  (MonoidHom.fst _ _).comp ψ

variable [Fintype I] [IsAlgClosed k]

theorem unramified_torus (χ : (T) →* kˣ) (ψ : (W) →* Torus k I)
    (h : ∀ w : W, w.val.2 = 1 → ψ w = torusParameter χ w) :
    ∃ (μ : kˣ) (ν : I → Fin 3 → kˣ), ψ = torusParameter (normalized μ ν χ) := by
  obtain ⟨μ,hμ⟩ := unramified_quotient (multiplierCharacter ψ)
    (multiplierCharacter (torusParameter χ)) (fun w hw => congrArg Prod.fst (h w hw))
  have hi (i : I) (j : Fin 3) := unramified_quotient (constituent ψ i j)
    (constituent (torusParameter χ) i j)
    (fun w hw => congrArg (fun a : Torus k I => a.2 i j) (h w hw))
  choose ν hν using hi
  refine ⟨μ,ν,MonoidHom.ext fun w => Prod.ext ?_ (funext fun i => funext fun j => ?_)⟩
  · rw [normalized_multiplier]
    exact hμ w
  change constituent ψ i j w = constituent (torusParameter (normalized μ ν χ)) i j w
  rw [normalized_parameter]
  exact hν i j w

theorem parameter_of_inertia (χ : (T) →* kˣ) (lc : IsLocallyConstant χ)
    (m : ℕ) (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m))
    (φ : (W) →* GroupAt k I)
    (h : ∀ w : W, w.val.2 = 1 → φ w = toralImage χ w) :
    ∃ (μ : kˣ) (ν : I → Fin 3 → kˣ), φ = toralImage (normalized μ ν χ) := by
  let _ : (weilWild t).Normal := weil_normal
  obtain ⟨ψ,hψ⟩ := toral_of_inertia (weilWild t) φ (torusParameter χ)
    (fun w hw => h w hw.2) (separates_inertia χ lc m dist)
  obtain ⟨μ,ν,e⟩ := unramified_torus χ ψ (fun w hw =>
    diagonal_injective ((hψ w).trans (h w hw)))
  subst ψ
  exact ⟨μ,ν,MonoidHom.ext fun w => (hψ w).symm⟩

end
end ACSP.Picard.Sim
