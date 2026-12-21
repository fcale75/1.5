import ACSP.ExtensionSign
import ACSP.RationalACSP
import ACSP.QuaternionicCuspidal

/-! # The quaternionic part of Theorem B from a central extension

Only the ordinary congruence subgroup theorem is assumed after
inversion. For the lower bound, the extension splits on rational
points and a nonidentity element of its compact central kernel lies
in the closure of the commutator subgroup.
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

set_option maxHeartbeats 3200000 in
theorem quaternionic_extension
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
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
    (p : E →* (N).H) [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (j : (B.hermitian (sig.diagonal m)).group →* E) (lift : ∀ r, p (j r) = (T).diagonal u r)
    (ct : Continuous p) (op : IsOpenMap p) (sur : Function.Surjective p)
    (V : OpenSubgroup E) (cv : IsCompact (V : Set E))
    (x : p.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := quaternionic_cuspidal_dichotomy sig dim hd nonHamilton higher higherPlane surfaces odd split U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ar := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) (PositiveNorms.model norms hd σ) neg pos
  exact ⟨h.iso.mpr (FiniteIsometries.double_of_extension B (sig.diagonal m)
    ambient.dense ar cen j lift ct op sur V cv x ne der),h.finite⟩

open FiniteIdeles
local notation "C" => arithmeticPrimes F

variable [Subsingleton (F →+* ℝ)]
local notation "norm₀" => normForms_of_one_place σ (And.left (hd σ))

set_option maxHeartbeats 2200000 in
theorem rational_extension (nh : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (forms : PlaneCoordinates.OddAttachments (rationalPrime σ hd nh).model
      (FiniteQuaternions.algebras B ((norm₀).ambient hd) (FiniteQuaternions.ordinary B))
      ((S).actions s) ((S).plane_standard s) C
      (FiniteIdeles.RationalPlace.reciprocity C (Progression.primes_arithmetic prime_progressions)))
    (surfaces : Picard.BallVanishing B.a)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
    (p : E →* (N).H) [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (j : (B.hermitian (sig.diagonal m)).group →* E) (lift : ∀ r, p (j r) = (T).diagonal u r)
    (ct : Continuous p) (op : IsOpenMap p) (sur : Function.Surjective p)
    (V : OpenSubgroup E) (cv : IsCompact (V : Set E))
    (x : p.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig ((norm₀).ambient hd) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := rational_dichotomy sig hd dim nh higher higherPlane forms surfaces U cp
  have norm := (norm₀).ambient hd
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have space := FiniteIsometries.opposite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have full : PerfectAndInverted ((T).diagonal u) :=
    ⟨(B.isometry_normal (sig.diagonal m) (Isotropic.normal B _ space)).1,higher⟩
  exact ⟨h.iso.mpr (FiniteIsometries.double_of_extension B (sig.diagonal m)
    ((T).strong u space).dense full cen j lift ct op sur V cv x ne der),h.finite⟩

end
end ACSP.Arithmetic
