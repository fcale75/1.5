import ACSP.RealizedSatakeOperators

/-! # Local comparison on a single principal series -/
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

/-- Only traces at almost all degree-one places need to be specified for
the representation used at the split place v. -/
def SeriesTraces : Prop :=
  ∀ (v : Pl) (ok : regularAt B v), degreeOne v →
    ∀ {T : Type} [AddCommGroup T] [Module K₂ T] [Nontrivial T]
      (δ : GL (Fin 2) (v.adicCompletion F) →* T ≃ₗ[K₂] T),
      Smooth δ → Admissible δ → (∀ W, Stable δ W → W ≠ ⊥ → W = ⊤) →
      IsTensorFactor (secondGL ok.2.some d J).factor τ δ →
      ∀ y, y ≠ 0 → ∀ H : Series (v.adicCompletionIntegers F).toSubring δ y,
      ∃ (ρ : Galois F →* GL (Fin 2) K₂)
        (α β : Galois (v.adicCompletion F) →* K₂ˣ),
        SatakeTraces P.norms (realizedComplex J M ir inf) ι ρ ∧
        (∀ g, (ρ ((Rec).decomposition v g)).val.trace = (α g).val + (β g).val) ∧
        WildCharacters v H.χ α β

theorem SeriesTraces.factors (hd : B.definite) (law : B.NormTheorem)
    (one : ∀ l : A, degreeOne l.val)
    (sat : SatakeAttachment P.norms r (realizedComplex J M ir inf) ι π)
    (h : SeriesTraces J d ι M ir inf) : ConstituentFactors J d reg τ π := by
  let c := M.constituent inf ir
  let O : Occurrence J.points.diagonal.range (realizedComplex J M ir inf) :=
    ⟨M.space,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have adm := O.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r)
  have : Nontrivial M.space := nontrivial_constituent c
  intro l T _ _ _ δ sm ad irr fac y ny H
  obtain ⟨ρ,α,β,tr,eq,wild⟩ := h l.val (reg l) (one l) δ sm ad irr fac y ny H
  refine ⟨α,β,fun g => ?_,wild⟩
  exact (SatakeAttachment.trace_eq J (smooth_constituent c) adm
    (restrict_simple c.stable c.simple) sat tr _).symm.trans (eq g)

/- A single nonzero vector fixed by the idelic centre suffices. -/
include ir in
theorem trivial_scalars {x : X} (nx : x ≠ 0) (sc : ∀ u, τ (J.points.scalar u) x = x) :
    ∀ u y, τ (J.points.scalar u) y = y := by
  let V := fixedSpace τ J.points.scalar.range
  have mem : x ∈ V := by
    rintro _ ⟨u,rfl⟩
    exact sc u
  have st : Stable τ V := by
    intro g y hy z hz
    have e := Subgroup.mem_center_iff.mp (J.points.central hz) g
    rw [← LinearEquiv.mul_apply,← map_mul,← e,map_mul,LinearEquiv.mul_apply,hy z hz]
  have top := ir V st ((Submodule.ne_bot_iff _).mpr ⟨x,mem,nx⟩)
  intro u y
  have my : y ∈ V := top.symm ▸ Submodule.mem_top
  exact my _ ⟨u,rfl⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
