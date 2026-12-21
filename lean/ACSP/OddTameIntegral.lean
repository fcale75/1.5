import ACSP.OddRankIntegral
import ACSP.RamifiedComplexForms

/-! # The integral congruence kernel from the tame case of local compatibility -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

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

open IntegralRows
open scoped Classical
local notation "d₀" => sig.diagonal m
local notation "C₀" => MonoidHom.ker (Principal.projection
  (IntegralRows.representation B (Fin 3 ⊕ Fin m) (sig.diagonal m)))
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

variable [IsTotallyReal F]

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_tame_invariance
    (r : RamifiedPrime B)
    (ambient : CentralityAtRankTwo B (sig.diagonal m) σ)
    (plane : CentralityAtRankTwo B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (forms : LocalGroups.TameAttachment (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) r.completion.model Z₁ ι)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    PrimeInvariance ((T).diagonal u) U := by
  let norm := PositiveNorms.model norms hd σ
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have c := central_at_finite_place B (sig.diagonal m ∘ Sum.inl) σ norm
    (i := 0) (j := 1) neg pos plane
  have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
    unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (c y.prime).orbits⟩
  obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
  have big := central_at_finite_place B (sig.diagonal m) σ norm
    (i := Sum.inl 0) (j := Sum.inl 1) neg pos ambient x.prime
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have compat : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.TameAttachment.compatibility
    (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
    (alg := r.completion.algebra) r.completion.model (Z₁) r.completion.norm_eq forms
  exact odd_orbit_prime sig dim hd r x (c r.v).orbits split surface ι (@compat)
    U cp big.orbits

set_option maxHeartbeats 4200000 in
include dim in
theorem odd_tame_integral
    (r : RamifiedPrime B)
    (ambient : CentralityAtRankTwo B (sig.diagonal m) σ)
    (plane : CentralityAtRankTwo B (sig.diagonal m ∘ Sum.inl) σ)
    (surface : Picard.FixedShimura B.a σ (Units.mk0 a sig.nonzero))
    (forms : r.ComplexForms (PositiveNorms.model norms hd σ)) :
    (Finite (MeasurableMeta ((T).diagonal u)) → Finite (Ab C₀)) ∧
    (Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F) →
      Nonempty (Ab C₀ ≃ₜ+ ZMod 2) ∧ Finite (Ab C₀)) := by
  obtain ⟨ι,attachment⟩ := RamifiedPrime.ComplexForms.tame r _ forms
  exact integral_of_rank_invariance sig hd (odd_tame_invariance sig dim hd r ambient plane
    surface ι attachment (box).level (box).level_compact)

end
end ACSP.Arithmetic
