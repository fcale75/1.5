import ACSP.CentralSplitVanishing
import ACSP.FixedSurfaceACSP
import ACSP.OneInversionPerfect

/-!
# Both quaternionic branches of Theorem B using centrality after inversion

Invariance for every prime characteristic is independent of rational
perfectness and the global metaplectic calculation. The order then follows
from both of these additional inputs for the ambient group only.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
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


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

set_option maxHeartbeats 4200000 in
include dim in
theorem quaternionic_place_vanishing
    (nonHamilton : B.splitAway → ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : CentralAway ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedUnitary B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  let norm := PositiveNorms.model norms hd σ
  have van := surface.unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  by_cases away : B.splitAway
  · obtain ⟨smaller,parameters⟩ := split away
    have forms := (parameters.forms σ hd norm).forms hd norm
    exact split_place_vanishing sig norm dim hd away (nonHamilton away) x higher higherPlane smaller
      forms surf U cp
  obtain ⟨r,h⟩ := odd (RamifiedPrime.exists_iff.mpr away)
  exact odd_place_vanishing sig norm dim hd r x higher higherPlane h.forms surf U cp

set_option maxHeartbeats 4200000 in
include dim in
theorem quaternionic_central_vanishing
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters ((T).diagonal u) U k := by
  obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
  exact quaternionic_place_vanishing sig dim hd (fun _ => nonHamilton) x (higher x.prime)
    higherPlane (surface.fixed sig.2.1 sig.other) odd split U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_place_surface
    (perf : Group.IsPerfect (B.hermitian (sig.diagonal m)).group)
    (nonHamilton : B.splitAway → ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : CentralAway ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedUnitary B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have := perf
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨_,_,_,_,_,_,iso⟩ := invariant_characters ((T).diagonal u) U cp ambient.dense size
  obtain ⟨j,_⟩ := iso (quaternionic_place_vanishing sig dim hd nonHamilton x higher
    higherPlane surface odd split U cp)
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

set_option maxHeartbeats 3800000 in
theorem quaternionic_from_unitary
    (nonHamilton : B.splitAway → ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : InvertedAt ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedUnitary B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have perf := FiniteIsometries.rational_perfect_quadratic (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher.quadratic
  exact quaternionic_place_surface sig dim hd perf nonHamilton x higher.centralAway
    higherPlane surface odd split pr U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_one_inversion
    (nonHamilton : ¬ Hamilton F D)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (higher : InvertedAt ((T).diagonal u) x.prime)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  exact quaternionic_from_unitary sig dim hd (fun _ => nonHamilton) x higher higherPlane
    (surface.fixed sig.2.1 sig.other) odd split pr U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_central_surface
    (perf : Group.IsPerfect (B.hermitian (sig.diagonal m)).group)
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
  exact quaternionic_place_surface sig dim hd perf (fun _ => nonHamilton) x (higher x.prime)
    higherPlane (surface.fixed sig.2.1 sig.other) odd split pr U cp

set_option maxHeartbeats 3600000 in
/-- With the full congruence theorem only on the ambient group, one
gets finiteness and the bound two without a global metaplectic input. -/
theorem quaternionic_ambient_dichotomy
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedLocalization B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddCuspidal r.model Z₁ ((S).actions s) ((S).plane_standard s))
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    AbelianDichotomy ((T).diagonal u) (congruence ρ U cp).ker := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := FiniteIsometries.second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have ar := FiniteIsometries.rational_perfect (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) hd norms (by simp; omega) neg pos higher
  have := ar.perfect
  have bound := FiniteIsometries.invariant_bound B (sig.diagonal m) U cp ambient.dense higher
  apply abelian_dichotomy ((T).diagonal u) U cp (sig.coordinates norm dim).symm ambient.dense bound
  intro ℓ hl
  obtain ⟨k,f,h,zero⟩ := quaternionic_central_vanishing sig dim hd nonHamilton
    (fun v => (higher v).centralAway) higherPlane surface odd split U cp ℓ hl
  exact ⟨k,f,h,invariant_in_coordinates ((T).diagonal u) U cp (sig.coordinates norm dim).symm zero⟩

end
end ACSP.Arithmetic
