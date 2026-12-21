import ACSP.IsometryCSP
import ACSP.IndefiniteStrong
import ACSP.FrameStrong
import ACSP.StrongStabilizer
import ACSP.MetaplecticCoordinates
import ACSP.DiagonalSignature
import ACSP.UnitaryVanishing
import ACSP.OddArithmetic
import ACSP.SplitArithmeticForm

/-!
# Theorem B for quaternionic groups, conditional on the arithmetic inputs

The surface input is stated over the CM field. IsometryCSP gives
independent ways to supply perfectness and the congruence theorems.
At an odd ramified place the normal subgroup theorem follows from
generation by transvections.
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

local notation "Q" => IsometryFactors.actions (FiniteIsometries.factors B
  (sig.diagonal m ∘ Sum.inl)) (FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl))

local notation "Z" => FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

set_option maxHeartbeats 2100000 in
theorem quaternionic_b
    (hd : B.definite) (nonHamilton : ¬ Hamilton F D)
    (rational : PerfectAndInverted ((T).diagonal u))
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.UnitaryVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z ((S).actions s) ((S).plane_standard s)).Definite,
          PlaneCoordinates.ClassicalForms Δ)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitDefinite (sig.diagonal m ∘ Sum.inl) Z)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have : Group.IsPerfect (B.hermitian (sig.diagonal m)).group := rational.perfect
  have perf : Group.IsPerfect H.group := Group.IsPerfect.ofSurjective
    (f := (sig.coordinates norm dim).toMonoidHom) (sig.coordinates norm dim).surjective
  have kernel_size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2 :=
    (order_in_coordinates ((T).diagonal u) (sig.coordinates norm dim).symm).trans size
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have plane := FiniteIsometries.strong_indefinite (d := sig.diagonal m ∘ Sum.inl)
    (i := 0) (j := 1) norm neg pos
  have pair := FiniteIsometries.strong_indefinite (d := firstTwo (sig.diagonal m ∘ Sum.inl))
    (i := 0) (j := 1) norm neg pos
  have unitary := FiniteIsometries.frame_approximation hd (sig.plane norm dim)
  have strong : (Q).SplitStrong := ⟨(S).strong_stabilizer_of_dense s pair.dense,unitary⟩
  have surf := surfaces.for_form hd sig norm dim
  by_cases away : B.splitAway
  · obtain ⟨inv,smaller,definite⟩ := split away
    exact split_arithmetic sig norm dim away nonHamilton inv perf hd ambient plane strong
      rational.inverted higherPlane smaller definite surf kernel_size U cp
  obtain ⟨r,Δ,forms⟩ := odd (RamifiedPrime.exists_iff.mpr away)
  exact odd_arithmetic_at_split r sig norm dim perf hd ambient plane strong
    rational.inverted higherPlane forms (AmbientPlane.LocalActions.surfaces ((S).plane_standard s) surf)
    kernel_size U cp

section Diagonal
variable {d : Fˣ}

local notation "P" => oneNegative d m
local notation "X" => FiniteIsometries.factors B (oneNegative d m)
local notation "Y" => FiniteIsometries.factors B (oneNegative d m ∘ Sum.inl)
local notation "x₀" => FiniteIsometries.standard B (oneNegative d m)
local notation "y₀" => FiniteIsometries.standard B (oneNegative d m ∘ Sum.inl)

set_option maxHeartbeats 2100000 in
/-- The normalized form of dimension n + 1, with n = 2 + m. The map
defining the congruence kernel is the finite diagonal itself. -/
theorem diagonal_b (neg : σ d.val < 0)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val)
    (hd : B.definite) (nonHamilton : ¬ Hamilton F D)
    (rational : PerfectAndInverted ((X).diagonal x₀))
    (higherPlane : ∀ v, InvertedAt ((Y).diagonal y₀) v)
    (surfaces : Picard.UnitaryVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        ∃ Δ : (r.model.coordinates Z ((Y).actions y₀) ((Y).plane_standard y₀)).Definite,
          PlaneCoordinates.ClassicalForms Δ)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((Y).diagonal y₀).comp
        (B.stabilizer ((P) ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitDefinite ((P) ∘ Sum.inl) Z)
    (size : Nat.card (MeasurableMeta ((X).diagonal x₀)) = 2)
    (U : OpenSubgroup (FiniteIsometries.groups B (P)).H) (cp : IsCompact (U : Set (FiniteIsometries.groups B (P)).H)) :
    let ρ := FiniteIsometries.diagonal B (P)
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let sig := oneNegative_signature hd neg other m
  have dim : 3 + m = finrank D ((Fin 3 ⊕ Fin m) → D) := by simp
  have same : sig.diagonal m = oneNegative d m := by
    unfold Signature.diagonal
    rw [show Units.mk0 d.val sig.nonzero = d from Units.ext rfl]
  have h := quaternionic_b sig norm dim hd nonHamilton
  let α := (sig.coordinates norm dim).symm
  let ρ := FiniteIsometries.diagonal B (sig.diagonal m)
  have direct (V : OpenSubgroup (FiniteIsometries.groups B (sig.diagonal m)).H)
      (cv : IsCompact (V : Set (FiniteIsometries.groups B (sig.diagonal m)).H))
      (iso : Nonempty (Ab (congruence (isometryDiagonal sig norm dim) V cv).ker ≃ₜ+ ZMod 2)) :
      Nonempty (Ab (congruence ρ V cv).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ V cv).ker) := by
    obtain ⟨e⟩ := iso
    let f := (abEquiv (change_kernel ρ V cv α).some.symm).trans e
    exact ⟨⟨f⟩,Finite.of_injective f f.injective⟩
  have go := fun ra hp su od sp sz V cv =>
    direct V cv (h ra hp su od sp sz V cv).1
  unfold ρ at go
  rw [same] at go
  exact go rational higherPlane surfaces odd split size U cp

end Diagonal

end
end ACSP.Arithmetic
