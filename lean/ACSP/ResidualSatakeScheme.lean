import ACSP.QuaternionicInertialInput
import ACSP.ResidualGroupScheme
import ACSP.PlaceTensorExistence

/-! # A finite group scheme for a residual Satake eigensystem above two -/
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


open Hecke.Wild
local notation "c" => realizedComplex J M ir inf

/-- Traces of the residual eigensystem at almost all degree-one places. -/
def ResidualSatake (ξ : Galois F →* GL (Fin 2) (Coeff 2)) : Prop :=
  IsLocallyConstant ξ ∧
    ∀ᶠ v in cofinite, degreeOne v → ∀ Q, NormalizedSatake P.norms c v Q →
      Reduces σ (ι.symm (-Q.coeff 1)) (ξ ((Rec).frob v)).val.trace

theorem ResidualSatake.integral
    (sat : SatakeAttachment P.norms r c ι π) (N : Hecke.IntegralModel π) :
    ResidualSatake J σ ι M ir inf (N.modRep σ) := by
  refine ⟨N.modRep_lc σ,?_⟩
  filter_upwards [sat.traces.2] with v hv
  intro deg Q hQ
  rw [← hv deg Q hQ,ι.symm_apply_apply]
  exact (N.reduces σ _).1

theorem ResidualSatake.agrees (hd : B.definite) (law : B.NormTheorem)
    (sat : SatakeAttachment P.norms r c ι π)
    {ξ : Galois F →* GL (Fin 2) (Coeff 2)}
    (h : ResidualSatake J σ ι M ir inf ξ) :
    TraceAtPrimes σ π ξ := by
  let z := M.constituent inf ir
  let O : Occurrence J.points.diagonal.range c :=
    ⟨M.space,z.stable,z.left,z.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have adm := O.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r)
  have : Nontrivial M.space := nontrivial_constituent z
  filter_upwards [NormalizedSatake.cofinite_unique J (smooth_constituent z) adm
    (restrict_simple z.stable z.simple) r,sat.traces.2,h.2] with v exist eq cmp
  obtain ⟨Q,hQ,_⟩ := exist.2.2
  intro deg
  have red := cmp deg Q hQ
  rwa [← eq deg Q hQ,ι.symm_apply_apply] at red

/-- The comparison is entirely in characteristic two. If the system occurs
absolutely irreducibly, one finite model with the indicated Frobenius
traces suffices. -/
def FiniteAtTwo : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X] (τ : L.H →* X ≃ₗ[K₂] X),
    Smooth τ → Admissible τ →
    ∀ (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional K₂ X)
      (M : ClassSet.Realization J.points.diagonal.range τ ι),
    (∀ u y, τ (J.points.scalar u) y = y) →
    (∃ x, x ≠ 0 ∧ (∀ g ∈ U.U, τ ((L.factor r).incl g) x = x)) →
    (∃ ξ, ResidualSatake J σ ι M ir inf ξ ∧ Absolute ξ) →
    ∃ ξ, ResidualSatake J σ ι M ir inf ξ ∧
      Nonempty (ResidualScheme (integralGalois r) ((Rec).decomposition r) ξ)

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
