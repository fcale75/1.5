import ACSP.CuspidalWild
import ACSP.OddCuspidalDepth

/-! # Theorem B at an odd division place with the ordinary wild test

Only nontriviality on wild inertia is required. A global twist
and comparison of Hecke eigenvalues give nonscalarity.
-/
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
theorem odd_wild_moving (r : RamifiedPrime B)
    (forms : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units) :
    PlaneCoordinates.OddMoving r.model Z₁ ((S).actions s) ((S).plane_standard s) := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  let norm := PositiveNorms.model norms hd σ
  have moving := LocalGroups.CuspidalWild.moving
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) r.completion.model Z₁ r.completion.norm_eq
    (PlaneCoordinates.norm_of_line r.model Z₁) hd norm r.prime_odd r.ramified.decay forms
  exact PlaneCoordinates.trace_cuspidal hd norm
    (moving.projective (Z₁).points (FiniteQuaternions.ordinary B)
      r.prime r.prime_odd r.over hd norm (Z₁).compact_normOne)

set_option maxHeartbeats 4700000 in
/-- Finiteness requires only ACSP at the inverted places. In particular
there is no restriction on the 2-part of the inverted kernel. -/
theorem odd_untwisted_finite
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t]) (odd : t ≠ 2)
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have moving := odd_wild_moving sig hd r forms
  have van := (surface.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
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
theorem odd_untwisted_order
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (ambientAb : FiniteAbAway ((T).diagonal u) x.prime)
    (division : FiniteAbAway ((S).diagonal s) r.v)
    (split : ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → SplitAt F p →
      ∀ y : Place B ℚ_[p], FiniteAbAway ((S).diagonal s) y.prime)
    (surface : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero))
    (forms : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F))
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have h := odd_cuspidal_ab_invariance sig dim hd r x ambientAb division split
    surface
    (odd_wild_moving sig hd r forms) U cp
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨⟨j⟩,_⟩ := h.order_two cp size
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic
