import ACSP.ConductorExists
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Additive characters at a completely split prime

One character on the rational local field supplies both the pairing
on symmetric matrices and the trace characters of principal subgroups.
-/
namespace ACSP.Picard
open Filter Topology
variable {t : ℕ} [Fact t.Prime]

theorem padic_valuation (x : ℚ_[t]) :
    x ∈ PadicInt.subring t ∨ x⁻¹ ∈ PadicInt.subring t := by
  rcases le_total ‖x‖ 1 with h|h
  · exact Or.inl h
  right
  rw [PadicInt.mem_subring_iff,norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem padic_lim (t : ℕ) [Fact t.Prime] :
    Tendsto (fun n : ℕ => (t : ℚ_[t])^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

theorem padic_nz (t : ℕ) [h : Fact t.Prime] : (t : ℚ_[t]) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.out.ne_zero

theorem residue_unit (a : ℤ_[t]) (h : PadicInt.toZMod a ≠ 0) : IsUnit a := by
  by_contra nu
  apply h
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal]
  exact nu

theorem residue_divisible (a : ℤ_[t]) (h : PadicInt.toZMod a = 0) : (t : ℤ_[t]) ∣ a := by
  rwa [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h

variable {k : Type} [Field k] [IsAlgClosed k]

theorem padic_conductor (tk : (t:k) ≠ 0) :
    ∃ (ψ : ℚ_[t] → kˣ) (ψ₀ : ZMod t → kˣ),
      Conductor (O := PadicInt.subring t) (t : PadicInt.subring t) PadicInt.toZMod ψ ψ₀ := by
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  exact conductor_exists padic_valuation residue_unit residue_divisible (padic_nz t)
    (show PadicInt.toZMod (t : ℤ_[t]) = 0 by rw [map_natCast,ZMod.natCast_self]) tk

noncomputable def padic_data {ψ : ℚ_[t] → kˣ} {ψ₀ : ZMod t → kˣ}
    (h : Conductor (O := PadicInt.subring t) (t : PadicInt.subring t) PadicInt.toZMod ψ ψ₀) :
    Sp.CharacterData ψ :=
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  h.characterData padic_valuation (padic_lim t)

end ACSP.Picard
