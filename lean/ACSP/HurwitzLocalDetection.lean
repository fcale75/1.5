import ACSP.HurwitzLocalSamples

/-! # A congruence invariant is determined by its residue values -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] {ψ : ℚ_[p] → kˣ}
    (A : Base (PadicInt.subring p) ψ)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p

def AtLevel (c : ℚ_[p]ˣ) (f : W) : Prop :=
  FixedShears A c f ∧ FixedShears A c (fourier A c f)

theorem exists_point (x : X) (hx : ∀ i, x i / R.s.val ∈ O) :
    ∃ z, point R z = x := by
  refine ⟨fun i => ⟨_,hx i⟩,?_⟩
  funext i
  change R.s.val * (x i / R.s.val) = x i
  exact mul_div_cancel₀ _ R.s.ne_zero

theorem detect {f : W} (h : AtLevel A c f) (hf : f ≠ 0) :
    sample R f ≠ 0 := by
  intro e
  apply hf
  apply Subtype.ext
  funext x
  change f.val x = 0
  by_contra hx
  obtain ⟨z,rfl⟩ := exists_point R x (support R A h.1 x hx)
  rw [← sample_point R A (support R A h.2),e] at hx
  exact hx rfl

theorem unit_value (hd : R.d = 1) {f : W} (h : AtLevel A c f) (x : X)
    (hx : ∀ i, x i / R.s.val ∈ O) : f.val x = f.val 0 := by
  obtain ⟨z,rfl⟩ := exists_point R x hx
  have m : periodVector R (point R z) := by
    intro i
    exact ⟨z i,by rw [hd,PadicInt.coe_one,mul_one]; rfl⟩
  simpa using period R A (support R A h.2) _ m 0

theorem unit_even (hd : R.d = 1) {f : W} (h : AtLevel A c f) (x : X) :
    f.val (-x) = f.val x := by
  have nz := support R A h.1
  have m : (∀ i, (-x) i / R.s.val ∈ O) ↔ ∀ i, x i / R.s.val ∈ O := by
    simp [neg_div]
  by_cases hx : ∀ i, x i / R.s.val ∈ O
  · rw [unit_value R A hd h x hx,unit_value R A hd h (-x) (m.mpr hx)]
  exact (not_ne_iff.mp (mt (nz _) (mt m.mp hx))).trans (not_ne_iff.mp (mt (nz _) hx)).symm

end
end ACSP.Hurwitz.LocalModel
