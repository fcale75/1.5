import ACSP.SurfaceTheorem
import ACSP.SplitDefinite
import ACSP.NonHamiltonIsometries

/-!
# Theorem B when every odd prime splits the quaternion algebra

The congruence theorem for the stabilizer is stated on rational
isometries using their original matrix entries. No assertion about the
closure of that stabilizer at any particular level is assumed.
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

set_option maxHeartbeats 1800000 in
theorem split_arithmetic
    (away : B.splitAway) (nonHamilton : ¬ Hamilton F D) (inv : B.Invariants)
    (perf : Group.IsPerfect H.group) (hd : B.definite)
    (ambient : StrongApproximation ((T).diagonal u) ⊤ (fun _ => ⊤))
    (plane : StrongApproximation ((S).diagonal s) ⊤ (fun _ => ⊤))
    (strong : (Q).SplitStrong)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (smaller : ∀ v, InvertedAt (((S).diagonal s).comp
      (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v)
    (definite : FiniteIsometries.SplitDefinite (sig.diagonal m ∘ Sum.inl) Z)
    (surf : SurfaceTheorem B (sig.diagonal m ∘ Sum.inl))
    (size : Nat.card (MeasurableMeta (isometryDiagonal sig norm dim)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig norm dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  apply nonHamilton_isometry_form sig norm dim perf cp hd ambient.dense plane.dense
    (fun v => (higher v).level U) _ nonHamilton size
  exact ⟨fun h => (RamifiedPrime.exists_iff.mp h away).elim,
    fun _ => definite.hypotheses hd strong
      (AmbientPlane.LocalActions.surfaces ((S).plane_standard s) surf) higherPlane smaller _,inv⟩

end
end ACSP.Arithmetic
