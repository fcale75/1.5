import ACSP.PlaneFullBlock

/-! # Odd ramification for Sp(2,1) with only abelian hypotheses after inversion -/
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
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal 0)
local notation "T" => FiniteIsometries.factors B (sig.diagonal 0)
local notation "S" => FiniteIsometries.factors B (sig.diagonal 0 ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal 0)
local notation "s" => FiniteIsometries.standard B (sig.diagonal 0 ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries


set_option maxHeartbeats 2400000 in
include dim in
theorem sp21_odd_invariance
    (r : RamifiedPrime B)
    (division : FiniteAbAway ((T).diagonal u) r.v)
    (split : UnboundedPlaces B (FiniteAbAway ((T).diagonal u)))
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    PrimeInvariance ((T).diagonal u) U := by
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have compat : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.ResidualOnFactors.compatibility
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms
  let norm := PositiveNorms.model norms hd σ
  let d := sig.diagonal 0 ∘ Sum.inl
  have neg : σ (d 0).val < 0 := sig.2.1
  have pos : 0 < σ (d 1).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := strong_indefinite (d := d) (i := 0) (j := 1) norm neg pos
  have small (v) (h : FiniteAbAway ((T).diagonal u) v) :
      FiniteOrbitsAway ((S).diagonal s) v :=
    (((S).full_block T s u h).abelian dense.dense (no_finite_images B d norm)).orbits
  obtain ⟨t,ht,_,_,x,hx⟩ := split.one 3
  have full := strong_indefinite (d := sig.diagonal 0)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos
  have ambient := (hx.abelian full.dense (no_finite_images B (sig.diagonal 0) norm)).orbits
  exact odd_orbit_prime sig dim hd r x (small _ division) (split.mono small)
    surface.full.fixed ι compat U cp ambient

set_option maxHeartbeats 2400000 in
theorem sp21_odd_acsp
    (r : RamifiedPrime B)
    (division : FiniteAbAway ((T).diagonal u) r.v)
    (split : UnboundedPlaces B (FiniteAbAway ((T).diagonal u)))
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Finite (Ab (congruence ρ U cp).ker) := by
  have h := sp21_odd_invariance sig dim hd r division split surface ι forms U cp
  obtain ⟨t,ht,gt,_,x,hx⟩ := split.one 2
  have := second B (sig.diagonal 0) U cp
  have := h.finite_at_split cp gt.ne' ((T).chart x) hx
  let norm := PositiveNorms.model norms hd σ
  let e := abEquiv (change_kernel ((T).diagonal u) U cp (sig.coordinates norm dim).symm).some
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 2400000 in
theorem sp21_odd_order
    (r : RamifiedPrime B)
    (division : FiniteAbAway ((T).diagonal u) r.v)
    (higher : ∀ᶠ v in cofinite, AtOdd.degreeOne v → TrivialAbAway ((T).diagonal u) v)
    (surface : Picard.FiniteHeckeSurface B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.ResidualOnFactors (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (laws : QuaternionicLaws B (sig.diagonal 0)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  have split : UnboundedPlaces B (FiniteAbAway ((T).diagonal u)) :=
    unbounded_of_degree_one B (higher.mono fun v h hv => (h hv).finite)
  have h := sp21_odd_invariance sig dim hd r division split surface ι forms U cp
  exact quaternionic_order_laws sig dim hd U cp h higher laws

end
end ACSP.Arithmetic
