import ACSP.QuaternionicSemistable
import ACSP.TameTraceTransfer
import ACSP.CuspidalQuotients

/-! # A Galois representation for each irreducible constituent suffices

The eigenvalues at good places determine the trace on the whole Galois
group. Only this trace enters the comparison at the auxiliary primes.
The local condition at the place above two is used on just one summand.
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

variable {X : Type} [AddCommGroup X] [Module K₂ X] (τ₀ : L.H →* X ≃ₗ[K₂] X)

def ConstituentFactors (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∀ l : A,
    ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X]
      (τ : GL (Fin 2) (l.val.adicCompletion F) →* X ≃ₗ[K₂] X),
      Smooth τ → Admissible τ → (∀ Z, Weil.Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      IsTensorFactor (secondGL (reg l).2.some d J).factor τ₀ τ →
      ∀ y, y ≠ 0 → ∀ H : Series (l.val.adicCompletionIntegers F).toSubring τ y,
      ∃ α β : Galois (l.val.adicCompletion F) →* K₂ˣ,
        (∀ g, (π ((Rec).decomposition l.val g)).val.trace = (α g).val + (β g).val) ∧
        WildCharacters l.val H.χ α β

def ConstituentAttachment (atTwo : (Galois F →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∃ π : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (π g).val i j)) ∧
    (∀ q : away S E, a q = (π ((Rec).frob q.val.val)).val.trace) ∧
    (∀ᶠ v in cofinite, (π ((Rec).frob v)).val.det = (v.asIdeal.absNorm : K₂)) ∧
    (∀ v ∉ E, (Rec).inertia v ≤ π.ker) ∧
    ConstituentFactors J d reg τ₀ π ∧
      ((∀ M : Hecke.IntegralModel π, Absolute (M.modRep σ)) → atTwo π)

theorem GenericAttachment.of_constituents
    {atTwo : (Galois F →* GL (Fin 2) K₂) → Prop}
    (cof : S ∈ cofinite) (fin : E.Finite) (nz : f ≠ 0)
    (attach : ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f),
      ConstituentAttachment J d S reg σ a Q.σ atTwo) :
    GenericAttachment J d S Y reg m σ f a atTwo := by
  have nf : pullClass Γ₀ V₀ K₂ f ≠ 0 := by
    intro eq
    exact nz (pullClass_injective (eq.trans (map_zero _).symm))
  obtain ⟨Q⟩ := exists_simple (regular L.H K₂) _ nf
  obtain ⟨π,ct,tr,det,ur,_,two⟩ := attach Q
  refine ⟨π,ct,tr,det,ur,fun _ => ⟨?_,two⟩⟩
  intro Q' l X' add mod nt τ sm ad irr ten y ny H
  obtain ⟨π',ct',tr',_,_,fac,_⟩ := attach Q'
  obtain ⟨α,β,eq,wild⟩ := fac l τ sm ad irr ten y ny H
  have same : ∀ᶠ q in cofinite, (π ((Rec).frob q)).val.trace = (π' ((Rec).frob q)).val.trace := by
    filter_upwards [cof,fin.compl_mem_cofinite] with v hv out
    let q : away S E := ⟨⟨v,hv⟩,out⟩
    exact (tr q).symm.trans (tr' q)
  exact ⟨α,β,fun g => (same_frobenius_trace ct' ct same _).trans (eq g),wild⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
