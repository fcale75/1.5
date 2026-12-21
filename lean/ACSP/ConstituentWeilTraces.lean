import ACSP.WeilTraceComparison
import ACSP.ParityLocalLattice

/-! # Local comparison for a character quotient of the Jacquet module

Evaluation at the identity supplies a nonzero Borel functional. A splitting
of the Weil trace and a separate wild trace identity suffice for the
auxiliary part of the constituent attachment in Theorem B.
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


def JacquetTraces (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∀ l : A,
    ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X]
      (τ : GL (Fin 2) (l.val.adicCompletion F) →* X ≃ₗ[K₂] X),
      Smooth τ → Admissible τ → (∀ Z, Weil.Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      IsTensorFactor (secondGL (reg l).2.some d J).factor τ₀ τ →
      ∀ χ : (Fin 2 → (l.val.adicCompletion F)ˣ) →* K₂ˣ, IsLocallyConstant χ →
      ∀ b : X →ₗ[K₂] K₂, b ≠ 0 →
        (∀ u ∈ upperOnes (Fin 2) (l.val.adicCompletion F), ∀ x, b (τ u x) = b x) →
        (∀ t x, b (τ (diagGL t) x) = (χ t).val * b x) →
        TraceComparison l.val χ π

theorem JacquetTraces.factors {π : Galois F →* GL (Fin 2) K₂}
    (ct : ∀ i j, Continuous (fun g => (π g).val i j)) (h : JacquetTraces J d reg τ₀ π) :
    ConstituentFactors J d reg τ₀ π := by
  intro l X' add mod nt τ sm ad irr ten y _ H
  let b : X' →ₗ[K₂] K₂ := (LinearMap.proj 1).comp H.f
  have eval (g x) : b (τ g x) = H.f x g := by
    change H.f (τ g x) 1 = _
    rw [H.equiv,one_mul]
  have nz : b ≠ 0 := by
    obtain ⟨g,_,ne⟩ := H.witness
    intro z
    exact ne ((eval g y).symm.trans (by rw [z,LinearMap.zero_apply]))
  have test := h l τ sm ad irr ten H.χ H.lc b nz
    (fun u hu x => by rw [eval]; simpa only [mul_one,b,LinearMap.comp_apply,LinearMap.proj_apply] using H.unip u hu x 1)
    (fun t x => by rw [eval]; simpa only [mul_one,b,LinearMap.comp_apply,LinearMap.proj_apply] using H.torus t x 1)
  exact test.ordered.extend ct

theorem ConstituentAttachment.of_traces {atTwo : (Galois F →* GL (Fin 2) K₂) → Prop}
    (π : Galois F →* GL (Fin 2) K₂)
    (ct : ∀ i j, Continuous (fun g => (π g).val i j))
    (tr : ∀ q : away S E, a q = (π ((Rec).frob q.val.val)).val.trace)
    (det : ∀ᶠ v in cofinite, (π ((Rec).frob v)).val.det = (v.asIdeal.absNorm : K₂))
    (ur : ∀ v ∉ E, (Rec).inertia v ≤ π.ker)
    (aux : JacquetTraces J d reg τ₀ π)
    (two : (∀ M : Hecke.IntegralModel π, Absolute (M.modRep σ)) → atTwo π) :
    ConstituentAttachment J d S reg σ a τ₀ atTwo :=
  ⟨π,ct,tr,det,ur,JacquetTraces.factors J d reg τ₀ ct aux,two⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
