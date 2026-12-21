import ACSP.ArithmeticPrimes
import ACSP.DegreeOneChebotarev
import ACSP.ArithmeticAttachments
import ACSP.ParityAboveTwo
import ACSP.ParityCuspidal
import ACSP.SurfaceB

/-!
# Quaternionic Theorem B with the local comparisons made explicit

The argument uses one system of global Frobenius elements for all
the auxiliary tests and the same finite adelic quaternion algebra
as for the spectral argument. Both quaternionic cases now use
Galois attachments only for individual cuspidal eigenforms.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles
def ParityParameters (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (R : FrobeniusPlaces F) (cft : ClassFieldTheory R) : Prop :=
  let C := R.reciprocity cft
  ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
    (∀ l, ∀ r : eligible d A,
      let q := secondBall r.property.2.1.some d J r.property.1
      (firstGL d J (A.v l)).CuspidalAt C J.points.diagonal.range
        (secondGL r.property.2.1.some d J).toPlace GeneralLinearGroup.det (principalGL q.d.O q.m)) ∧
    ∀ v : Pl, ∀ two : (2 : 𝓞 F) ∈ v.asIdeal,
      AtOdd.localAttachment J d (eligible d A) C v two


theorem ParityParameters.forms {R : FrobeniusPlaces F} {cft : ClassFieldTheory R}
    (h : ParityParameters d J R cft) (τ : F →+* ℝ) (ar : R.arithmetic)
    {T : Counting Pl} (pos : T.Positive Set.univ) (ch : T.Chebotarev R.frob)
    (dense : DegreeOneDense R.frob {w | AtOdd.degreeOne w} below) (hd : B.definite)
    (norm : B.NormTheorem) :
    SplitParameters d J := by
  let C := R.reciprocity cft
  obtain ⟨b,h⟩ := h
  have gal := R.local_data ar cft
  let abelian := (R.characters ar cft).quadratic
  refine ⟨C,b,?_⟩
  intro A gt
  obtain ⟨attach,two⟩ := h A gt
  refine ⟨attach,parity_of_comparisons J d _ _ C norm pos ch ?_⟩
  exact fun v hv => AtOdd.comparisons_of_classical J d _ _ C ⟨gal,dense⟩ v hv
    (AtOdd.local_of_cuspidal J d _ _ C τ hd norm (AtOdd.eligible_cofinite d A) abelian (fun _ => rfl) v hv
      (two v hv))

end FiniteIsometries
end
end ACSP.Arithmetic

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


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

section
variable (norms : PositiveNorms F) (hd : B.definite)
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

/- With the reduced norm theorem available also for auxiliary quaternion
algebras, no perfectness or finite generation assumption is needed. -/
set_option maxHeartbeats 2100000 in
theorem surface_parity
    (nonHamilton : ¬ Hamilton F D)
    (ch : (Counting.byNorm F).Chebotarev FiniteIdeles.frobeniusAt)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.primes ch))
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s) (FiniteIdeles.primes ch) cft)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.ParityParameters (sig.diagonal m ∘ Sum.inl) Z₁ (FiniteIdeles.primes ch) cft)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (norms.model hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  refine surface_b_from_norms sig dim norms hd nonHamilton higher higherPlane surfaces ?_ ?_ size U cp
  · intro ram
    obtain ⟨r,h⟩ := odd ram
    exact ⟨r,_,h.parameters (FiniteIdeles.primes_arithmetic ch) hd (norms.model hd σ)⟩
  intro away
  obtain ⟨inv,csp,parameters⟩ := split away
  exact ⟨inv,csp,parameters.forms σ (FiniteIdeles.primes_arithmetic ch)
    (Counting.positive_all F) ch ch.degree_one_dense hd (norms.model hd σ)⟩
end

end
end ACSP.Arithmetic
