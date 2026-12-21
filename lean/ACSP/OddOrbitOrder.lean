import ACSP.OddOrbitInvariance
import ACSP.OddPolynomial
import ACSP.TensorCompatibility
import ACSP.FixedShimura

/-! # Theorem B at an odd ramified place using finite orbits after inversion -/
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


set_option maxHeartbeats 850000 in
include dim in
theorem odd_orbit_prime
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (division : FiniteOrbitsAway ((S).diagonal s) r.v)
    (split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)))
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (ambient : FiniteOrbitsAway ((T).diagonal u) x.prime) :
    PrimeInvariance ((T).diagonal u) U := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have h : LocalGroups.CuspidalPolynomial (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.TensorCompatibility.polynomial
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq hd (PositiveNorms.model norms hd σ)
      (Z₁).compact_normOne forms
  let norm := PositiveNorms.model norms hd σ
  have wild : LocalGroups.CuspidalWild (Z₁).points
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units :=
    LocalGroups.CuspidalSatake.wild Z₁ (LocalGroups.CuspidalPolynomial.satake (Z₁).points h)
  have moving := odd_wild_moving sig hd r wild
  have sep : Picard.FixedSeparation B.a (Units.mk0 a sig.nonzero) := surface.betti.localization.toral.separation sig.2.1 sig.other
  have van := (sep.fixed sig.2.1 sig.other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
    (van.for_form hd sig norm dim)
  exact odd_orbit_invariance sig norm dim hd r x ambient division split moving.forms surf U cp

set_option maxHeartbeats 850000 in
theorem odd_orbit_finite
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (division : FiniteOrbitsAway ((S).diagonal s) r.v)
    (split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)))
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (odd : t ≠ 2) (ambient : FiniteAbAway ((T).diagonal u) x.prime) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have ambientDense := strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have orbits := (ambient.abelian ambientDense.dense (no_finite_images B (sig.diagonal m) norm)).orbits
  have h := odd_orbit_prime sig dim hd r x division split surface ι forms U cp orbits
  have : Finite (Ab (congruence ((T).diagonal u) U cp).ker) :=
    h.finite_at_split cp odd ((T).chart x) ambient
  let e := abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 850000 in
theorem odd_orbit_order
    (r : RamifiedPrime B)
    {t : ℕ} [Fact t.Prime] (x : Place B ℚ_[t])
    (division : FiniteOrbitsAway ((S).diagonal s) r.v)
    (split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)))
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (ambient : FiniteOrbitsAway ((T).diagonal u) x.prime)
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  have : SecondCountableTopology (N).H := second B (sig.diagonal m) U cp
  have h := odd_orbit_prime sig dim hd r x division split surface ι forms U cp ambient
  have sc := RealIsometries.signature_simply sig hd m
  have lc (τ : F →+* ℝ) : LocallyPathConnectedSpace (RealIsometries.points B (sig.diagonal m) τ) :=
    IsometryPath.locally_connected (B.localModel τ) (localDiagonal (sig.diagonal m) τ)
  have size := RealIsometries.metaplectic B (sig.diagonal m) sc lc pr U cp
  obtain ⟨⟨j⟩,_⟩ := h.order_two cp size
  let e := (abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some).trans j
  exact ⟨⟨e⟩,Finite.of_injective e e.injective⟩

end
end ACSP.Arithmetic

