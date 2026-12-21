import ACSP.GeometricSplitAttachment
import ACSP.DualTateMaps
import ACSP.ParitySchemeTraces

/-! # Using the geometric representation at places above two

A split place uses the Tate module, hence the dual of the cohomological
representation. At a division place take semistable periods of the
cohomological representation itself, before passing to the dual. -/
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

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


local notation "Rec" => QuadraticForms.quadraticReciprocity F

open GLTwo


variable (ι : PadicAlgCl 2 ≃+* ℂ)

open LocalGroups Weil
variable {X : Type} [AddCommGroup X] [Module K₂ X] {τ : L.H →* X ≃ₗ[K₂] X}
    (M : ClassSet.Realization J.points.diagonal.range τ ι) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (inf : ¬ FiniteDimensional K₂ X)
    {π : Galois F →* GL (Fin 2) K₂}

open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

def GeometricAtTwo (condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X] (τ : L.H →* X ≃ₗ[K₂] X),
    Smooth τ → Admissible τ →
    ∀ (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional K₂ X)
      (M : ClassSet.Realization J.points.diagonal.range τ ι),
    (∀ u y, τ (J.points.scalar u) y = y) →
    (∃ x, x ≠ 0 ∧ (∀ g ∈ U.U, τ ((L.factor r).incl g) x = x) ∧
      (B.divisionAt r → NormVector (P := P) r τ x)) →
    ∃ π, GeometricSatake J ι M ir inf r π ∧
      condition (π.comp ((Rec).decomposition r))

set_option maxHeartbeats 2700000

theorem GeometricAtTwo.traces
    {geom arith : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop}
    (toDual : ∀ ρ, geom ρ → arith (dualTwo.comp ρ))
    (h : GeometricAtTwo J U ι geom) : SatakeAtTwo J U σ ι arith := by
  intro X _ _ _ τ sm ad ir inf M cen vec _
  obtain ⟨π,sat,cmp⟩ := h τ sm ad ir inf M cen vec
  exact ⟨dualTwo.comp π,(sat.arithmetic J ι M ir inf).traces,toDual _ cmp⟩

theorem GeometricAtTwo.split
    (h : GeometricAtTwo J U ι (fun ρ => LocalLattices r (dualTwo.comp ρ))) :
    SatakeAtTwo J U σ ι (LocalLattices r) :=
  h.traces J U σ ι (fun _ e => e)

theorem GeometricAtTwo.division (h : GeometricAtTwo J U ι TwoLines.Period.steinberg) :
    SatakeAtTwo J U σ ι TwoLines.NonzeroMonodromy :=
  h.traces J U σ ι (fun _ e => e.periods.comparison.dual)

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
