import ACSP.SignaturePerfect
import ACSP.CentralQuaternionic
import ACSP.RealFrameSignature
import ACSP.CuspidalDepth
import ACSP.OddAutomorphicOrder

/-! # Theorem B with Galois representations only for infinite-dimensional forms -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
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

open FiniteIsometries

set_option maxHeartbeats 4700000 in
omit [IsTotallyReal F] [FiniteDimensional D W] [CharZero D] in
theorem odd_depth_moving (r : RamifiedPrime B)
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) :
    PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  let norm := PositiveNorms.model norms hd σ
  have auto : LocalGroups.AutomorphicGalois (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalDepth.automorphic
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq
      hd norm r.prime r.prime_odd r.over forms
  have large := auto.large (Z₁).points hd norm (Z₁).compact_normOne
  have iff := LocalGroups.trace_iff_large
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) r.prime_odd r.ramified.decay
  exact PlaneCoordinates.trace_cuspidal hd norm (iff.mpr large)

set_option maxHeartbeats 4700000 in
theorem odd_cuspidal_depth
    (r : RamifiedPrime B)
    (higher : ∀ᶠ v in cofinite, (∃ t : ℕ, Balls.DegreeOneAt v t) →
      TrivialAbAway ((T).diagonal u) v)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (double : HasDoubleClass ((T).diagonal u))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have h := odd_cuspidal_ab_dichotomy sig dim hd r higher division split
    (surface.separation sig.2.1 sig.other) (odd_depth_moving sig hd r forms) U cp
  exact ⟨h.iso.mpr double,h.finite⟩

set_option maxHeartbeats 4700000 in
/-- Finiteness requires only ACSP at the inverted places. In particular
there is no restriction on the 2-part of the inverted kernel. -/
theorem odd_acsp_after_inversion
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have moving := odd_depth_moving sig hd r forms
  have sep := surface.separation sig.2.1 sig.other
  have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  have fixed := odd_finite_ab_vanishing sig norm dim hd r x ambientAb division split
    moving.forms surf U cp
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambient := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have : Finite (Ab (congruence ((T).diagonal u) U cp).ker) :=
    finite_of_adelic_invariance (δ := (T).diagonal u) ambient.dense
      (dense_commutator B (sig.diagonal m) norm) cp odd ((T).chart x) ambientAb fixed
  let e := abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 4700000 in
/-- For exact order, one inverted ambient kernel with finite abelianization
suffices when the all-place metaplectic calculation is available. -/
theorem odd_one_place_order
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have h := odd_cuspidal_ab_invariance sig dim hd r x ambientAb division split
    (surface.separation sig.2.1 sig.other)
    (odd_depth_moving sig hd r forms) U cp
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨⟨j⟩,_⟩ := h.order_two cp size
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

set_option maxHeartbeats 4700000 in
/-- The arithmetic assumptions here use the finite-index subgroup
formulation of strong CSP after inversion and the all-place metaplectic kernel. -/
theorem odd_from_strong_csp
    (r : RamifiedPrime B)
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (plane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
  exact odd_one_place_order sig dim hd r x (higher x.prime).odd_ab.finite
    (plane r.v).odd_ab.finite ⟨0,fun _ _ _ _ y => (plane y.prime).odd_ab.finite⟩
    surface forms pr U cp

set_option maxHeartbeats 4700000 in
/-- Rational perfectness follows from the plane calculation. -/
theorem odd_from_centrality
    (r : RamifiedPrime B)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (plane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalDepth (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have perf := signature_perfect B hd sig m
  have moving := odd_depth_moving sig hd r forms
  have sep := surface.separation sig.2.1 sig.other
  have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  exact odd_central_order sig norm dim hd r perf higher plane moving.forms surf size U cp

set_option maxHeartbeats 3800000 in
theorem quaternionic_from_centrality
    (nonHamilton : ¬ Hamilton F D)
    (higher : ∀ v, CentralAway ((T).diagonal u) v)
    (higherPlane : ∀ v, CentralAway ((S).diagonal s) v)
    (surface : Picard.FixedToralVanishing B.a σ (Units.mk0 a sig.nonzero))
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        LocalGroups.CuspidalDepth (Z₁).points
          (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (split : B.splitAway →
      (∀ v, CentralInSubgroup ((S).diagonal s)
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)) v) ∧
      FiniteIsometries.SplitCuspidal (sig.diagonal m ∘ Sum.inl) Z₁)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  by_cases away : B.splitAway
  · obtain ⟨t,_,_,_,⟨x⟩⟩ := further_place B 2 3
    exact quaternionic_place_surface sig dim hd (signature_perfect B hd sig m)
      (fun _ => nonHamilton) x (higher x.prime) higherPlane
      ((surface.separation sig.2.1 sig.other).fixed sig.2.1 sig.other)
      (fun ne => False.elim (RamifiedPrime.exists_iff.mp ne away)) split pr U cp
  obtain ⟨r,forms⟩ := odd (RamifiedPrime.exists_iff.mpr away)
  exact odd_from_centrality sig dim hd r higher higherPlane surface forms pr U cp

end
end ACSP.Arithmetic
