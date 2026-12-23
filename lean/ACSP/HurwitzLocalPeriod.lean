import ACSP.HurwitzLocalExchange

/-! # The period lattice from the support of the Fourier transform -/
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

def periodVector (R : Scale c) (v : X) : Prop :=
  ∀ i, ∃ b : ℤ_[p], v i = R.s.val * (R.d:P) * b

theorem phase_integral (u x : X) (hu : periodVector R u)
    (hx : ∀ i, x i / R.s.val ∈ O) : 2*c.val * (u ⬝ᵥ x) ∈ O := by
  rw [dotProduct,Finset.mul_sum]
  apply (PadicInt.subring p).sum_mem
  intro i _
  obtain ⟨b,e⟩ := hu i
  have t : 2*c.val*(u i*x i) = (R.u.val:P)*b*(x i / R.s.val) := by
    rw [e,← R.relation]
    field_simp
  rw [t]
  exact (PadicInt.subring p).mul_mem
    ((PadicInt.subring p).mul_mem R.u.val.property b.property) (hx i)

omit [CharP k 2] in
theorem modulation_fixed {f : W} (h : Bound R f) (u : X) (hu : periodVector R u) :
    modulate A c u f = f := by
  apply Subtype.ext
  funext x
  rw [modulate_val]
  by_cases hx : f.val x = 0
  · rw [hx,mul_zero]
  rw [A.trivial _ (phase_integral R u x hu (h x hx)),Units.val_one,one_mul]

theorem period {f : W} (h : Bound R (fourier A c f))
    (v : X) (hv : periodVector R v) (x : X) : f.val (x+v) = f.val x := by
  have t : translate A c (-v) f = f := by
    apply (fourier A c).injective
    rw [translate_fourier,neg_neg,modulation_fixed R A h v hv]
  rw [← sub_neg_eq_add,← translate_val A (c := c),t]

end
end ACSP.Hurwitz.LocalModel
