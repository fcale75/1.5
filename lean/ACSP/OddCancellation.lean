import ACSP.IntegralTestTwo

/-! # Removal of an odd denominator by the Tate module test -/
namespace ACSP.Inversion.Integrality
open Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
variable {F I W : Type} [Field F] [NumberField F] [AddCommGroup W]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable {H : AddSubgroup W} (L : ℕ → AddSubgroup W)
    (cancel : ∀ p : ℕ, p.Prime → Odd p → Cancels H (L p) p)

include cancel in
theorem OddIntegral.integral {x : W} (h : OddIntegral H x)
    (localAt : ∀ p : ℕ, p.Prime → Odd p → x ∈ L p) : x ∈ H := by
  obtain ⟨n,odd,den⟩ := h
  induction n using Nat.recOnMul generalizing x with
  | zero => simp at odd
  | one => simpa using den
  | prime p hp => exact cancel p hp odd x (localAt p hp odd) den
  | mul a b ha hb =>
    rw [mul_smul] at den
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    exact hb localAt ob (ha (fun p hp op => (L p).nsmul_mem (localAt p hp op) _) oa den)

theorem OddIntegral.smul {x : W} (h : OddIntegral H x) (n : ℕ) : OddIntegral H (n • x) := by
  obtain ⟨m,odd,den⟩ := h
  exact ⟨m,odd,by rw [smul_comm]; exact H.nsmul_mem den _⟩

theorem OddIntegral.halve {x : W} (h : OddIntegral H x) (d : (2:ℕ) • x ∈ H) : x ∈ H := by
  obtain ⟨m,⟨a,rfl⟩,den⟩ := h
  rw [add_smul,mul_comm,mul_smul,one_smul] at den
  exact (H.add_mem_cancel_left (H.nsmul_mem d a)).mp den

theorem OddIntegral.descend {x : W} (h : OddIntegral H x) (c : ℕ)
    (m : (2^c : ℕ) • x ∈ H) : x ∈ H := by
  induction c with
  | zero => simpa using m
  | succ c ih =>
    rw [pow_succ',mul_smul] at m
    exact ih ((h.smul _).halve m)

include cancel in
theorem OddIntegral.divisible {x : W} (h : OddIntegral H x) (c : ℕ)
    (localAt : ∀ p : ℕ, p.Prime → Odd p → (2^c : ℕ) • x ∈ L p) :
    x ∈ H := h.descend c ((h.smul _).integral L cancel localAt)

end
end ACSP.Inversion.Integrality
