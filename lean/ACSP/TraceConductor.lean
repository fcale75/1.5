import ACSP.PadicCharacter
import ACSP.ConductorScaling

/-!
# The inverse different from the conductor of a character

A character of the rational local field with conductor the integers
has exactly the integers as its kernel, by density of natural numbers.
After composition with the local trace its conductor is the trace dual
of the integers. A generator simultaneously normalizes the character.
-/
namespace ACSP.Sp.Parameter
open ACSP.Picard
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {ψ : ℚ_[p] → kˣ} {ψ₀ : ZMod p → kˣ}

theorem rational_kernel
    (h : Conductor (O := PadicInt.subring p) (p : PadicInt.subring p) PadicInt.toZMod ψ ψ₀)
    (x : ℚ_[p]) : ψ x = 1 ↔ x ∈ PadicInt.subring p := by
  refine ⟨fun hx => h.conductor x ?_, h.trivial x⟩
  intro a
  have cont : IsLocallyConstant (fun y : ℤ_[p] => ψ (x * y.val)) :=
    h.smooth.comp_continuous (continuous_const.mul continuous_subtype_val)
  change ψ (x * (a : ℤ_[p]).val) = 1
  induction (a : ℤ_[p]) using DenseRange.induction_on PadicInt.denseRange_natCast with
  | hp => exact cont.isClosed_fiber 1
  | ih n =>
    induction n with
    | zero => simpa using h.trivial 0 (Subring.zero_mem _)
    | succ n ih =>
      rw [Nat.cast_succ, PadicInt.coe_add, PadicInt.coe_one, mul_add, mul_one, h.add, ih, hx, one_mul]

variable {P : Type} [NontriviallyNormedField P] [ProperSpace P] {O : Subring P}

def TraceDual (O : Subring P) (tr : P →+ ℚ_[p]) (β : Pˣ) : Prop :=
  ∀ x : P, (∀ y ∈ O, tr (β.val * (x*y)) ∈ PadicInt.subring p) ↔ x ∈ O

def traceCharacter (tr : P →+ ℚ_[p])
    (h : Conductor (O := PadicInt.subring p) (p : PadicInt.subring p) PadicInt.toZMod ψ ψ₀) :
    Multiplicative P →* kˣ where
  toFun x := ψ (tr x.toAdd)
  map_one' := by
    change ψ (tr 0) = 1
    rw [map_zero]
    exact h.trivial _ (Subring.zero_mem _)
  map_mul' x y := by rw [toAdd_mul, map_add, h.add]

theorem trace_generator (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1)
    (tr : P →+ ℚ_[p]) (ct : Continuous tr) (onto : Function.Surjective tr)
    (h : Conductor (O := PadicInt.subring p) (p : PadicInt.subring p) PadicInt.toZMod ψ ψ₀) :
    ∃ β : Pˣ, TraceDual O tr β ∧ SelfDual O (scaled (traceCharacter tr h) β.val) := by
  obtain ⟨z,hz⟩ := h.nt
  let a : PadicInt.subring p := (z.val : PadicInt.subring p)
  have ha : PadicInt.toZMod a = z := by
    change PadicInt.toZMod (z.val : ℤ_[p]) = z
    rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨x,hx⟩ := onto ((p : PadicInt.subring p).val⁻¹ * a.val)
  have nt : traceCharacter tr h (.ofAdd x) ≠ 1 := by
    change ψ (tr x) ≠ 1
    rw [hx, h.induce]
    exact fun e => hz ((congrArg ψ₀ ha).symm.trans e)
  obtain ⟨β,d⟩ := conductor_scale (ψ := traceCharacter tr h) ball
    (h.smooth.comp_continuous ct) ⟨x,nt⟩
  refine ⟨β,?_,d⟩
  intro r
  exact ⟨fun e => d.detect r (fun y hy => (rational_kernel h _).mpr (e y hy)),
    fun hr y hy => (rational_kernel h _).mp (d.integral (r*y) (O.mul_mem hr hy))⟩

end
end ACSP.Sp.Parameter
