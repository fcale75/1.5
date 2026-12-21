import ACSP.ParityConstituent

/-! # Local hypotheses above two for a single automorphic constituent

In the split case it suffices to realize stable lattices in the local
representation. The global integral representation is supplied separately.
At a division place only the unramified norm type is tested.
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

open TwoLines.LatticeAtTwo

def LocalLattices (r : Pl) (ρ : Galois (r.adicCompletion F) →* GL (Fin 2) K₂) : Prop :=
  ∀ (E : IntermediateField ℚ_[2] K₂) [FiniteDimensional ℚ_[2] E],
    ∀ T : Galois (r.adicCompletion F) →* GL (Fin 2) (order E),
      (∀ i l, Continuous (fun g => (T g).val i l)) →
      (∃ b : GL (Fin 2) K₂, ∀ g, (order K₂).subtype.mapMatrix ((T g).val.map (orderMap E)) =
        (b⁻¹ * ρ g * b).val) → Nonempty (SchemeLattice (integralGalois r) T)

variable (ι : PadicAlgCl 2 ≃+* ℂ)

def LocalComparison (condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop) : Prop :=
  ∀ (E A : Set Pl), E.Finite → ∀ hr : r ∈ E, A ⊆ E → r ∉ A →
    ∀ (reg : ∀ q : A, regularAt B q.val), (∀ q : A, degreeOne q.val) →
    ∀ (m : A → ℕ) (_ : A) (Y : L.Box), Y.U r = U.U →
    (∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q)) →
    ∀ un : regularOff J d Y E,
      ∀ a : away S E → K₂, AtLevel J d S Y reg σ a ι hr un
        (fun ρ => condition (ρ.comp ((Rec).decomposition r)))

theorem LocalComparison.split (hd : B.definite) (law : B.NormTheorem)
    (cof : S ∈ cofinite) (ns : ¬ B.divisionAt r)
    (h : LocalComparison J d S U σ ι (LocalLattices r)) :
    SplitTateSchemeInput J d S U σ := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig
  obtain ⟨π,ct,tr,det,off,aux⟩ := AtLevel.attach J d S Y reg m σ x a ι hd law cof
    fin nz cusp eig (fun dv => (ns dv).elim)
      (atTwo := fun ρ => LocalLattices r (ρ.comp ((Rec).decomposition r)))
      (h E A fin hr sub out reg one m t Y ur lev un a)
  refine ⟨π,ct,tr,det,off,fun mv => ?_⟩
  obtain ⟨fac,loc⟩ := aux mv
  exact ⟨fac,fun irr => TateSchemeLift.of_local ((Rec).decomposition_continuous r) ct (loc irr)⟩

theorem LocalComparison.division (hd : B.definite) (law : B.NormTheorem)
    (cof : S ∈ cofinite) (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (h : LocalComparison J d S (DivisionReduction.atReduction J dv two) σ ι
      TwoLines.Period.steinberg) :
    DivisionSteinbergInput J d S σ dv two := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig _ chr
  refine AtLevel.attach J d S Y reg m σ x a ι hd law cof fin nz cusp eig ?_
    (h E A fin hr sub out reg one m t Y ur lev un a)
  intro _ Q
  obtain ⟨χ,units,sq,eq⟩ := chr
  have H := DivisionReduction.translations J dv two Y ur
  exact ⟨χ,units,sq,fun g => image_scalar Q (H.normalizes g) (eq g)⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
