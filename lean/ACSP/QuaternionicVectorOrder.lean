import ACSP.TwoAxisCentrality
import ACSP.OddVectorOrder
import ACSP.QuaternionicParameterOrder

/-! # Theorem B from vector orbits for the specified forms -/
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


set_option maxHeartbeats 2300000 in
theorem quaternionic_vector_order
    (nonHamilton : ¬ Hamilton F D)
    (ambient : ∀ v, OpenOrbitAway (FiniteIsometries.diagonal B (sig.diagonal m)) v
      (B.vectorFixer (sig.diagonal m) (Sum.inl 1)))
    (one : Nonempty (RamifiedPrime B) → ∀ v,
      OpenOrbitAway (FiniteIsometries.diagonal B (sig.diagonal m ∘ Sum.inl)) v
        (B.vectorFixer (sig.diagonal m ∘ Sum.inl) 1))
    (both : B.splitAway → ∀ v, BothOrbitsAway B (sig.diagonal m ∘ Sum.inl) 0 1 v ∧
      BothOrbitsAway B (firstTwo (sig.diagonal m ∘ Sum.inl)) 0 1 v)
    (P : Picard.Correspondences F)
    (surface : Picard.SurfaceVanishingFor B.a σ P (Units.mk0 a sig.nonzero))
    (ramified : Nonempty (RamifiedPrime B) →
      ∃ (r : RamifiedPrime B) (ι : PadicAlgCl 2 ≃+* ℂ),
        LocalGroups.TensorTrace (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
          (alg := r.completion.algebra) (Z₁).points r.completion.model ι)
    (other : B.splitAway → ∀ (v : Balls.Place F) (two : (2 : 𝓞 F) ∈ v.asIdeal),
        ¬ (B.divisionAt v ↔ Odd (localDegree v)) →
        ParityTraceForms (sig.diagonal m ∘ Sum.inl) Z₁ v two)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H))
    (pr : Nonempty (MeasurableMeta (((T).diagonal u).prod
      (RealIsometries.diagonal B (sig.diagonal m))) ≃+ RootDual F)) :
    let ρ := isometryDiagonal sig (PositiveNorms.model norms hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  let norm := PositiveNorms.model norms hd σ
  let d := sig.diagonal m ∘ Sum.inl
  have neg : σ (d 0).val < 0 := sig.2.1
  have pos : 0 < σ (d 1).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  by_cases away : B.splitAway
  · obtain ⟨v,two,wrong⟩ := exists_wrong_place hd nonHamilton away
    have signs (ν : F →+* ℝ) (ne : ν ≠ σ) (l : Fin 3) : 0 < ν (d l).val := by
      by_cases eq : l = 0
      · subst l
        exact sig.other ν ne
      have oneval : d l = 1 := positive_entries _ _ _ (fun h => eq (Sum.inl.inj h))
      rw [oneval,Units.val_one,map_one]
      exact zero_lt_one
    have plane (w) := axis_central B d norm hd (i := 0) (j' := 1) neg pos signs w (both away w).1
    have small : CentralityWithPair B (firstTwo d) σ := fun _ w _ =>
      axis_central B (firstTwo d) norm hd (i := 0) (j' := 1) neg pos
        (fun ν ne l => signs ν ne (axes (Sum.inl l))) w (both away w).2
    have binary := binary_centrality (d := d) norm neg pos small
    have split : UnboundedPlaces B (FiniteOrbitsAway ((S).diagonal s)) :=
      unbounded_of_eventual B ⟨0,fun _ _ _ _ y => (plane y.prime).orbits⟩
    obtain ⟨t,ht,_,_,x,_⟩ := split.one 3
    have ab := (vector_abelian B (sig.diagonal m) norm (i := Sum.inl 0)
      (j := Sum.inl 1) neg pos x.prime (ambient x.prime)).orbits
    exact parity_orbit_order sig dim hd two wrong x plane binary surface.full
      (other away v two wrong).local_forms U cp ab pr
  have h := RamifiedPrime.exists_iff.mpr away
  obtain ⟨r,ι,forms⟩ := ramified h
  have : ProperSpace r.completion.Carrier := FiniteDimensional.proper (r.v.adicCompletion F) _
  have compat : LocalGroups.TensorCompatibility (Z₁).points ι
      (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units := LocalGroups.TensorTrace.compatibility
      (r := (r.model.coordinates Z₁ ((S).actions s) ((S).plane_standard s)).units)
      (alg := r.completion.algebra) (Z₁).points r.completion.model r.completion.norm_eq
      ((FiniteIdeles.awayFromTwo_iff r.v).mpr r.odd) forms
  exact odd_vector_order sig dim hd r ambient (one h) P surface ι (@compat) U cp pr

end
end ACSP.Arithmetic
