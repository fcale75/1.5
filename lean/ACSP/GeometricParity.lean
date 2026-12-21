import ACSP.GeometricAtTwo

/-! # The parity comparison from geometric local-global compatibility -/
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
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

theorem LocalComparison.monodromy (hd : B.definite) (law : B.NormTheorem)
    (cof : S ∈ cofinite) (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (h : LocalComparison J d S (DivisionReduction.atReduction J dv two) σ ι
      TwoLines.NonzeroMonodromy) :
    DivisionGenericInput J d S σ dv two := by
  intro E A fin hr sub out reg one m t Y ur lev un x nz cusp a eig _ chr
  refine AtLevel.attach J d S Y reg m σ x a ι hd law cof fin nz cusp eig ?_
    (h E A fin hr sub out reg one m t Y ur lev un a)
  intro _ Q
  obtain ⟨χ,units,sq,eq⟩ := chr
  have H := DivisionReduction.translations J dv two Y ur
  exact ⟨χ,units,sq,fun g => image_scalar Q (H.normalizes g) (eq g)⟩

end AtOdd

def GeometricParity (d : Fin 3 → Fˣ) (J : LocalAlgebras B P)
    (v : Pl) (two : (2 : 𝓞 F) ∈ v.asIdeal) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ,
    AtOdd.GeometricSplitAttachment J d ι ∧
    (∀ ns : ¬ B.divisionAt v, AtOdd.GeometricAtTwo J
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) ι
      (fun ρ => AtOdd.LocalLattices v (LocalInertia.dualTwo.comp ρ))) ∧
    (∀ dv : B.divisionAt v, AtOdd.GeometricAtTwo J
      (DivisionReduction.atReduction J dv two) ι TwoLines.Period.steinberg)

set_option maxHeartbeats 1600000 in
theorem GeometricParity.models {two : (2 : 𝓞 F) ∈ v.asIdeal}
    (hd : B.definite) (law : B.NormTheorem) (h : GeometricParity d J v two) :
    ParityOneModelComparison d J v two := by
  obtain ⟨ι,odd,split,div⟩ := h
  have aux := odd.arithmetic J d ι
  obtain ⟨b,hb⟩ := (aux.conductors J d ι).eventual hd law
  refine ⟨b,fun A gt => ⟨hb A gt,?_,?_⟩⟩
  · intro ns
    have loc := AtOdd.SatakeAtTwo.level J d (eligible d A) _ AtOdd.reduction ι hd law aux
      (AtOdd.GeometricAtTwo.split J _ _ ι (split ns))
    exact AtOdd.SplitTateSchemeInput.residual _ _ _ _ _
      (AtOdd.LocalComparison.split J d _ _ _ ι hd law (AtOdd.eligible_cofinite d A) ns loc)
  intro dv
  have loc := AtOdd.SatakeAtTwo.level J d (eligible d A) _ AtOdd.reduction ι hd law aux
    (AtOdd.GeometricAtTwo.division J _ _ ι (div dv))
  exact AtOdd.LocalComparison.monodromy J d _ _ ι hd law (AtOdd.eligible_cofinite d A) dv two loc

end FiniteIsometries
end
end ACSP.Arithmetic
