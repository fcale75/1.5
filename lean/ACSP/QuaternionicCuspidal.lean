import ACSP.OddCuspidalACSP
import ACSP.SplitCuspidalParity
import ACSP.QuaternionicACSP

/-! # Theorem B from cuspidal forms over the totally real ground field

If every odd prime splits, the division case above two uses the
cyclic index inequality proved over the quadratic field of the lines.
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
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local notation "Q" => IsometryFactors.actions (FiniteIsometries.factors B
  (sig.diagonal m ∘ Sum.inl)) (FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl))

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

omit [IsTotallyReal F] [CharZero D] in
include hd in
/-- When all odd places split, a non-Hamilton algebra differs from Hamilton's above 2. -/
theorem exists_wrong_place (nonHamilton : ¬ Hamilton F D) (away : B.splitAway) :
    ∃ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal ∧ ¬ (B.divisionAt v ↔ Odd (localDegree v)) := by
  by_contra h
  apply nonHamilton
  exact (LocalQuaternion.invariants_everywhere B).identify hd away
    (fun v hv => Classical.byContradiction fun ne => h ⟨v,hv,ne⟩)

set_option maxHeartbeats 3200000 in
theorem quaternionic_cuspidal_dichotomy
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  refine quaternionic_of_forms sig dim hd nonHamilton higher higherPlane surfaces ?_ ?_ U cp
  · intro ram
    obtain ⟨r,h⟩ := odd ram
    exact ⟨r,_,h.forms⟩
  intro sp
  obtain ⟨smaller,parameters⟩ := split sp
  exact ⟨smaller,parameters.forms σ hd norm⟩

set_option maxHeartbeats 3200000 in
theorem quaternionic_cuspidal
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (met : HasDoubleClass (isometryDiagonal sig (PositiveNorms.model norms hd σ) dim))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := quaternionic_cuspidal_dichotomy sig dim hd nonHamilton higher higherPlane surfaces
    odd split U cp
  have a := (double_in_coordinates ((T).diagonal u)
    (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm).mp met
  exact ⟨h.iso.mpr a,h.finite⟩

end
end ACSP.Arithmetic
