import ACSP.ParityPrincipalSeries

/-! # The comparison above two is independent of auxiliary levels -/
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

/-- The only conditions on an automorphic vector are trivial central character,
invariance at the specified place over two and, in the division case,
the specified norm character there. -/
def ComparisonAboveTwo (condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X] (τ : L.H →* X ≃ₗ[K₂] X),
    Smooth τ → Admissible τ →
    ∀ (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional K₂ X)
      (M : ClassSet.Realization J.points.diagonal.range τ ι),
    (∀ u y, τ (J.points.scalar u) y = y) →
    (∃ x, x ≠ 0 ∧ (∀ g ∈ U.U, τ ((L.factor r).incl g) x = x) ∧
      (B.divisionAt r → NormVector (P := P) r τ x)) →
    ∃ π, SatakeAttachment P.norms r (realizedComplex J M ir inf) ι π ∧
      ((∀ N : Hecke.IntegralModel π, Absolute (N.modRep σ)) →
        condition (π.comp ((Rec).decomposition r)))

def PrincipalSeriesComparison : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X] (τ : L.H →* X ≃ₗ[K₂] X),
    Smooth τ → Admissible τ →
    ∀ (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional K₂ X)
      (M : ClassSet.Realization J.points.diagonal.range τ ι),
    (∀ u y, τ (J.points.scalar u) y = y) → SeriesTraces J d ι M ir inf

set_option maxHeartbeats 1800000 in
theorem ComparisonAboveTwo.level (hd : B.definite) (law : B.NormTheorem)
    {condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop}
    (aux : PrincipalSeriesComparison J d ι)
    (above : ComparisonAboveTwo J U σ ι condition) :
    LocalComparison J d S U σ ι condition := by
  intro E A fin hr _ _ reg one _ _ Y ur _ un a X _ _ _ τ sm ad ir inf real x nx fix eig norm
  obtain ⟨M⟩ := real
  have sc (u) : τ (J.points.scalar u) x = x :=
    fix _ (show J.points.scalar u ∈ J.points.scalar.range ⊔ Y.level.toSubgroup from
      (le_sup_left : J.points.scalar.range ≤ J.points.scalar.range ⊔ Y.level.toSubgroup)
        ⟨u,rfl⟩)
  have fx : x ∈ fixedSpace τ Y.level.toSubgroup :=
    fun g hg => fix g ((le_sup_right : Y.level.toSubgroup ≤ J.points.scalar.range ⊔
      Y.level.toSubgroup) hg)
  have center := trivial_scalars J ir nx sc
  have loc (g) (hg : g ∈ U.U) : τ ((L.factor r).incl g) x = x :=
    fx _ ((Y.incl_mem g).mpr (ur.symm ▸ hg))
  obtain ⟨π,sat,two⟩ := above τ sm ad ir inf M center ⟨x,nx,loc,norm⟩
  have fac := SeriesTraces.factors J d reg ι M ir inf hd law one sat
    (aux τ sm ad ir inf M center)
  have ops := fun q : P.norms.primes Y.level r r =>
    SatakeAttachment.scalar_level J M sm ad ir inf hd law sat Y.level_compact q nx fx sc
  have off (v : Pl) (out : v ∉ E) :
      (Rec).inertia v ≤ π.ker ∧ (π ((Rec).frob v)).val.det = (v.asIdeal.absNorm : K₂) := by
    let q : away Set.univ E := ⟨⟨v,Set.mem_univ _⟩,out⟩
    have op := ops (primeAt J d Set.univ Y hr un q)
    exact ⟨op.1,op.2.2⟩
  refine ⟨π,sat.1,?_,?_,fun v out => (off v out).1,fac,two⟩
  · intro q
    exact smul_left_injective K₂ nx ((eig q).symm.trans
      (ops (primeAt J d S Y hr un q)).2.1)
  filter_upwards [fin.compl_mem_cofinite] with v hv
  exact (off v hv).2

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
