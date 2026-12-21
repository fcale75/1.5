import ACSP.ConstituentAttachment
import ACSP.DivisionNormLevel

/-! # The eigenvector in a single cuspidal representation

The center acts trivially. At a division place above two the additional
norm eigenvector condition descends to every irreducible quotient.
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


variable (ι : PadicAlgCl 2 ≃+* ℂ)

def NormVector (r : Pl) {X : Type} [AddCommGroup X] [Module K₂ X]
    (τ : L.H →* X ≃ₗ[K₂] X) (x : X) : Prop :=
  ∃ χ : (r.adicCompletion F)ˣ →* K₂ˣ, (∀ u ∈ localUnits r, χ u = 1) ∧
    (∀ u, χ u ^ 2 = 1) ∧ ∀ g, τ ((L.factor r).incl g) x = (χ (P.norms.n r g)).val • x

def AtLevel (hr : r ∈ E) (un : regularOff J d Y E)
    (atTwo : (Galois F →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] [Nontrivial X]
    (τ : L.H →* X ≃ₗ[K₂] X), Smooth τ → Admissible τ →
    (∀ Z, Weil.Stable τ Z → Z ≠ ⊥ → Z = ⊤) → ¬ FiniteDimensional K₂ X →
    Nonempty (Realization Γ₀ τ ι) →
    ∀ x, x ≠ 0 → (∀ u ∈ V₀, τ u x = x) →
    (∀ q : away S E, ∑ g ∈ reps J d S Y hr un q, τ g x = a q • x) →
    (B.divisionAt r → NormVector (P := P) r τ x) →
    ConstituentAttachment J d S reg σ a τ atTwo

include ι in
theorem cuspidal.infinite (hd : B.definite) (law : B.NormTheorem) (v : Pl)
    (cusp : cuspidal J Y f) :
    ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f),
      ¬ FiniteDimensional K₂ (cyclic (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f) ⧸ Q.N) := by
  let D₀ : ClassData Γ₀ := ⟨squareFactors_range B J.points.diagonal,
    fun U => J.points.finite_at_level J.compact_normOne hd law U v,Y.level,Y.level_compact⟩
  let _ : Finite (Classes Γ₀ Y.level.toSubgroup) := D₀.fin Y.level
  let _ : Fintype (Classes Γ₀ Y.level.toSubgroup) := Fintype.ofFinite _
  let g := f ∘ forgetLevel Γ₀ Y.level.toSubgroup V₀
  have eq : pullClass Γ₀ V₀ K₂ f = pullClass Γ₀ Y.level.toSubgroup K₂ g := by
    funext b
    exact congrArg f (forgetLevel_mk (Γ := Γ₀) (show Y.level.toSubgroup ≤ V₀ from le_sup_right) b).symm
  rw [eq]
  intro Q
  exact LocalGroups.infinite_quotient J D₀ ι Q hd law Y.level_compact cusp

theorem AtLevel.attach (hd : B.definite) (law : B.NormTheorem) (cof : S ∈ cofinite)
    (fin : E.Finite) {hr : r ∈ E} {un : regularOff J d Y E}
    {atTwo : (Galois F →* GL (Fin 2) K₂) → Prop}
    (nz : f ≠ 0) (cusp : cuspidal J Y f) (eig : eigen J d S Y f a hr un)
    (dv : B.divisionAt r → ∀ Q : SimpleQuotient (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f),
      NormVector (P := P) r Q.σ (imageVector Q))
    (h : AtLevel J d S Y reg σ a ι hr un atTwo) :
    GenericAttachment J d S Y reg m σ f a atTwo := by
  apply GenericAttachment.of_constituents J d S Y reg m σ f a cof fin nz
  intro Q
  let D₀ : ClassData Γ₀ := ⟨squareFactors_range B J.points.diagonal,
    fun U => J.points.finite_at_level J.compact_normOne hd law U r,Y.level,Y.level_compact⟩
  have op : IsOpen (V₀ : Set L.H) := Subgroup.isOpen_mono le_sup_right Y.level.isOpen
  let M := occurrence Q op
  have nt : Nontrivial (cyclic (regular L.H K₂) (pullClass Γ₀ V₀ K₂ f) ⧸ Q.N) :=
    ⟨imageVector Q,0,Q.nz⟩
  exact h Q.σ M.smooth_target (M.admissible D₀.fin) Q.irreducible
    (cuspidal.infinite J Y f ι hd law r cusp Q) ⟨M.realization D₀ ι⟩
    (imageVector Q) Q.nz (image_fixed Q)
    (fun q => image_hecke Q (representatives J d S Y hr un q) (eig q)) (fun b => dv b Q)

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
