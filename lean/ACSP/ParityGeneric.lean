import ACSP.QuaternionicNewvectorComparison
import ACSP.SemistableLattice
import ACSP.TorsionLattice
import ACSP.IrreducibleLattices

/-! # A single stable lattice for all the local comparisons in Theorem B -/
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

def GenericFactors (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f), ∀ l : A,
    ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X]
      (τ : GL (Fin 2) (l.val.adicCompletion F) →* X ≃ₗ[K₂] X),
      Smooth τ → Admissible τ → (∀ Z, Weil.Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      IsTensorFactor (secondGL (reg l).2.some d J).factor Q.σ τ →
      ∀ y, y ≠ 0 → ∀ H : Series (l.val.adicCompletionIntegers F).toSubring τ y,
      ∃ α β : Galois (l.val.adicCompletion F) →* K₂ˣ,
        (∀ g, (π ((Rec).decomposition l.val g)).val.trace = (α g).val + (β g).val) ∧
        WildCharacters l.val H.χ α β

theorem GenericFactors.integral {π : Galois F →* GL (Fin 2) K₂} (M : Hecke.IntegralModel π)
    (h : GenericFactors J d Y reg f π) : FactorComparison J d Y reg f M.τ := by
  intro Q l X add mod nt τ sm ad irr ten y ny H
  obtain ⟨α,β,tr,w⟩ := h Q l τ sm ad irr ten y ny H
  exact ⟨α,β,fun g => (M.trace _).trans (tr g),w⟩

def GenericAttachment (atTwo : (Galois F →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∃ π : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (π g).val i j)) ∧
    (∀ q : away S E, a q = (π ((Rec).frob q.val.val)).val.trace) ∧
    (∀ᶠ v in cofinite, (π ((Rec).frob v)).val.det = (v.asIdeal.absNorm : K₂)) ∧
    (∀ v ∉ E, (Rec).inertia v ≤ π.ker) ∧
    (moves J d Y reg m f → GenericFactors J d Y reg f π ∧
      ((∀ M : Hecke.IntegralModel π, Absolute (M.modRep σ)) → atTwo π))

theorem GenericAttachment.integral {atTwo : (Galois F →* GL (Fin 2) K₂) → Prop}
    {onLattice : (Galois F →* GL (Fin 2) (order K₂)) → Prop}
    (transfer : ∀ {π : Galois F →* GL (Fin 2) K₂} (M : Hecke.IntegralModel π),
      atTwo π → onLattice M.τ)
    (h : GenericAttachment J d S Y reg m σ f a atTwo) :
    FactorAttachment J d S Y reg m σ f a onLattice := by
  obtain ⟨π,ct,tr,det,ur,cmp⟩ := h
  let M := Hecke.integralModel π ct
  refine ⟨M.τ,M.cont,fun q => (tr q).trans (M.trace _).symm,?_,?_,?_⟩
  · filter_upwards [det] with v hv using (M.det _).trans hv
  · intro v out
    rw [M.kernel]
    exact ur v out
  · intro mv
    obtain ⟨fac,localTwo⟩ := cmp mv
    exact ⟨fac.integral J d Y reg f M,fun irr => transfer M (localTwo (fun N => M.absolute N σ irr))⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
