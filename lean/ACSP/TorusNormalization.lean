import ACSP.ArtinDegree

/-! # The normalization of a character of the split torus

Allow an independent unramified character in every coordinate,
including the common multiplier. The multiplier does not enter a coroot.
-/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t
variable [Fintype I] (μ : kˣ) (ν : I → Fin 3 → kˣ)

def torusTwist : (T) →* kˣ where
  toFun x := μ ^ x.1.val.valuation * ∏ i, ∏ j, ν i j ^ (x.2 i j).val.valuation
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,Units.val_mul,
      Padic.valuation_mul (Units.ne_zero _) (Units.ne_zero _),zpow_add,Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm]

theorem torusTwist_smooth : IsLocallyConstant (torusTwist (t := t) μ ν) := by
  have h : Continuous (fun x : T => (x.1.val.valuation,
      fun i j => (x.2 i j).val.valuation)) :=
    (valuation_continuous.comp continuous_fst).prodMk
      (continuous_pi fun i => continuous_pi fun j =>
        valuation_continuous.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))
  exact (IsLocallyConstant.iff_continuous _ |>.mpr h).comp
    (fun z => μ ^ z.1 * ∏ i, ∏ j, ν i j ^ z.2 i j)

theorem torusTwist_coordinate (i : I) (j : Fin 3) (u : ℚ_[t]ˣ) :
    torusTwist μ ν (diagonalUnit i j u) = ν i j ^ u.val.valuation := by
  change μ ^ (1:ℚ_[t]).valuation * (∏ l, ∏ a, ν l a ^
    (if l = i ∧ a = j then u else 1).val.valuation) = _
  rw [Padic.valuation_one,zpow_zero,one_mul,Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp
    · intro b _ ne
      simp [ne]
    simp
  · intro b _ ne
    simp [ne]
  simp

def normalized (ξ : (T) →* kˣ) := torusTwist μ ν * ξ

theorem normalized_smooth {ξ : (T) →* kˣ} (lc : IsLocallyConstant ξ) :
    IsLocallyConstant (normalized μ ν ξ) := (torusTwist_smooth μ ν).mul lc

theorem normalized_coordinate (ξ : (T) →* kˣ) (i : I) (j : Fin 3) (w : W) :
    normalized μ ν ξ (diagonalUnit i j (artin t w)) =
      (splitParameter ν).characters ξ i j w := by
  rw [normalized,MonoidHom.mul_apply,torusTwist_coordinate,artin_degree]
  rfl

end
end ACSP.Picard.Sim
