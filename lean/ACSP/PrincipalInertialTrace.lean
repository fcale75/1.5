import ACSP.ParitySatake
import ACSP.InertialUnitComponent
import ACSP.CyclicQuotientTrace
import ACSP.TameEuler
import ACSP.WeilTraceComparison

/-! # The principal series comparison only needs the trace on inertia -/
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
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra LocalInertia.inertia_normal

/-- Neither Frobenius eigenvalues at v nor a splitting of the local
Galois trace on its decomposition group are required. -/
def InertialValues (v : Pl) (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ)
    (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ (_ : Fact (below v).Prime) (e : v.adicCompletion F ≃+* ℚ_[below v]),
    Continuous e ∧ Continuous e.symm ∧ ∀ g ∈ inertia (v.adicCompletion F),
    (π ((Rec).decomposition v g)).val.trace =
      (χ (GLTwo.coordinate 0 (unitComponent e g))).val +
      (χ (GLTwo.coordinate 1 (unitComponent e g))).val

theorem InertialValues.compare {χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ}
    (h : InertialValues v χ π) : TraceComparison v χ π := by
  obtain ⟨hp,e,ct,cs,tr⟩ := h
  let a (i : Fin 2) := χ.comp ((GLTwo.coordinate i).comp (unitComponent e))
  constructor
  · exact trace_split_cyclic_quotient (inertia (v.adicCompletion F)) (arithmetic_lift v).choose
      (π.comp ((Rec).decomposition v)) (a 0) (a 1) tr
  refine ⟨hp,e,ct,cs,?_⟩
  intro g hg
  rw [tr _ (wild_inertia (transport_wild e ct hg)),unitComponent_transport]

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
