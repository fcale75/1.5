import ACSP.OddSatakeTraces
import ACSP.WildTraceInterpolation

/-! # Theorem B from independent finite-precision trace comparisons at the spherical primes -/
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


open LocalGroups

theorem WildTransfer.iff_precision (r : RamifiedPrime B) (law : B.NormTheorem) :
    WildTransfer r law ↔
      let J := FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)
      ∃ (φ : WildParameter r.v r.completion.Carrier) (ι : PadicAlgCl 2 ≃+* ℂ),
        SphericalTests J ι r.v ∧ WildTraceComparison (r := r.divisionPlace) J φ ι ∧
          PreservesNormalizedLevel r.v φ := by
  have : ProperSpace r.completion.Carrier :=
    FiniteDimensional.proper (r.v.adicCompletion F) _
  rw [WildTransfer.iff_degree_one]
  apply exists_congr
  intro φ
  apply exists_congr
  intro ι
  constructor
  · rintro ⟨good,wild,depth⟩
    exact ⟨GlobalSatake.tests _ ι _ good,wild,depth⟩
  rintro ⟨test,wild,depth⟩
  exact ⟨WildTraceComparison.spherical (r := r.divisionPlace)
    (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) φ ι wild test,wild,depth⟩

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable (hd : B.definite)
local notation "norms" => QuadraticForms.reduced_norm F
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

open FiniteIsometries

open IntegralRows
open scoped Classical

local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)
variable [IsTotallyReal F]

set_option maxHeartbeats 4500000 in
include dim in
theorem odd_spherical_precision
    (r : RamifiedPrime B)
    (ambient : Affine.centrality (sig.diagonal m) B.a B.b σ)
    (plane : Affine.centrality (sig.diagonal m ∘ Sum.inl) B.a B.b σ)
    (mp : Affine.restrictionOrder (sig.diagonal m) B.a B.b)
    (spectral : Picard.PELRestriction F)
    (surface : ∀ ball : Picard.BallCoordinates B.a σ (Units.mk0 a sig.nonzero),
      ball.compared spectral.spectrum)
    (φ : WildParameter r.v r.completion.Carrier)
    (ι : PadicAlgCl 2 ≃+* ℂ)
    (good : SphericalTests (Z₁) ι r.v)
    (localTraces : WildTraceComparison (r := r.divisionPlace) (Z₁) φ ι)
    (depth : PreservesNormalizedLevel r.v φ) :
    Principal.ModelOrderTwo ((standardModel B (Fin 3 ⊕ Fin m) (sig.diagonal m)).transport
      (sig.coordinates (PositiveNorms.model norms hd σ) dim).symm) := by
  obtain ⟨ball⟩ := Picard.BallCoordinates.exists_of_signs
    (c := Units.mk0 a sig.nonzero) (fun ν => (hd ν).1) (σ := σ) sig.2.1
  exact odd_geometric_depth sig dim hd r ambient plane mp spectral.spectrum
    (ball.surface (surface ball))
    ((WildTransfer.iff_precision r _).mpr ⟨φ,ι,good,localTraces,depth⟩)

end
end ACSP.Arithmetic

