import ACSP.ParityJoint
import ACSP.NormComponent
import ACSP.StableLattice

/-! # Galois attachment for individual eigenforms at the prescribed levels -/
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
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


def moves : Prop :=
  ∀ l : A, ∃ X g, (chosen J d reg l).Level (m l) X g ∧
    ClassSet.translate K₂ Γ₀ V₀ (P.norms.ν.ker.subtype ((chosen J d reg l).i g)) f ≠ f

def attached : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order K₂), (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ q : away S E, a q = (ρ (C.frob q.val.val)).val.trace.val) ∧
    (moves J d Y reg m f →
      let τ := (GeneralLinearGroup.map σ).comp ρ
      TwoLines.outside C.inertia E ≤ τ.ker ∧ (∀ g, σ (ρ g).val.det = 1) ∧
      (∀ l : A, Nonempty (TwoLines.LocalTransfer (chosen J d reg l) f (inc J d reg l) σ
        τ (C.decomposition l.val) (localWild C l.val))) ∧
      (Absolute τ → ComparisonAtTwo σ ρ M))

def cuspidal : Prop :=
  ∀ [Fintype (Classes Γ₀ Y.level.toSubgroup)], LocalGroups.OrthogonalToNorms P.norms
    (U := Y.level) (f ∘ forgetLevel Γ₀ Y.level.toSubgroup V₀)

def eigen (hr : r ∈ E) (un : regularOff J d Y E) : Prop :=
  ∀ q, hecke K₂ Γ₀ V₀ (reps J d S Y hr un q) f = a q • f

def CuspidalInput : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E, ∀ f : forms J Y, f ≠ 0 → cuspidal J Y f →
    ∀ a : away S E → K₂, eigen J d S Y f a hr un →
      attached J d S C M Y reg m σ f a

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

