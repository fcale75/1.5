import ACSP.ClassicalParameters
import ACSP.PerfectByReversal
import ACSP.SurfaceVanishing

/-!
# The spectral input for both cases of Theorem B

Use the direct limit of ordinary singular cohomology of the
explicit complex ball quotients for every totally real base field.
The signature supplies strong approximation for the full group, the
plane and the stabilizer, as well as the required split factors of
the special unitary groups.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)

local notation "Z" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

set_option maxHeartbeats 2100000 in
theorem surface_b
    (hd : B.definite) (nonHamilton : ¬ Hamilton F D)
    (rational : PerfectAndInverted ((T).diagonal u))
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite,
          PlaneCoordinates.ClassicalParameters Δ)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitParameters (sig.diagonal m ∘ Sum.inl) Z)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  refine quaternionic_b sig norm dim hd nonHamilton rational higherPlane
    (surfaces.unitary (fun ν => (hd ν).1)) ?_ ?_ size U cp
  · intro ram
    obtain ⟨r,Δ,forms⟩ := odd ram
    exact ⟨r,Δ,forms.forms hd norm⟩
  intro away
  obtain ⟨inv,csp,forms⟩ := split away
  exact ⟨inv,csp,forms.forms hd norm⟩

section
variable (norms : PositiveNorms F) (hd : B.definite)
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

/- With the reduced norm theorem available also for auxiliary quaternion
algebras, no perfectness or finite generation assumption is needed. -/
set_option maxHeartbeats 2100000 in
theorem surface_b_from_norms
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).Definite,
          PlaneCoordinates.ClassicalParameters Δ)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitParameters (sig.diagonal m ∘ Sum.inl) Z₁)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (norms.model hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have rational := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  exact surface_b sig (norms.model hd σ) dim hd nonHamilton rational higherPlane
    surfaces odd split size U cp
end

end
end ACSP.Arithmetic
