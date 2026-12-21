import ACSP.SatakeCofinite

/-! # A trace test for the local comparison

The realization used at a division prime can be identified just by
traces at almost all unramified primes of absolute residue degree one. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}

theorem traces_of_degree_one
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (π g).val i j))
    (agree : ∀ᶠ v in cofinite, degreeOne v →
      (π ((R).frob v)).val.trace = (ρ ((R).frob v)).val.trace)
    (g : Galois F) : (π g).val.trace = (ρ g).val.trace := by
  have cont {τ : Galois F →* GL (Fin 2) K₂}
      (c : ∀ i j, Continuous (fun g => (τ g).val i j)) :
      Continuous (fun x => (τ x).val.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (c 0 0).add (c 1 1)
  have exc := (mem_cofinite.mp agree).image below
  refine closure_minimal ?_ (isClosed_eq (cont cs) (cont ct)) (degree_one_dense F _ exc g)
  rintro x ⟨v,hv,out,h⟩
  have ok : (π ((R).frob v)).val.trace = (ρ ((R).frob v)).val.trace :=
    of_not_not fun bad => out ⟨v,fun a => bad (a hv),rfl⟩
  exact (TwoLines.trace_eq (π.map_isConj h)).symm.trans
    (ok.trans (TwoLines.trace_eq (ρ.map_isConj h)))

def SatakeAttachment (N : Norms (F := F) L) (p : Pl)
    (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    ∀ v : Pl, v ≠ p → AwayFromTwo v →
      ∀ P, NormalizedSatake N σ v P → (R).inertia v ≤ ρ.ker ∧
        (ρ ((R).frob v)).val.charpoly.map e.toRingHom = P

def SatakeTraces (N : Norms (F := F) L)
    (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) (π : Galois F →* GL (Fin 2) K₂) : Prop :=
  (∀ i j, Continuous (fun g => (π g).val i j)) ∧
    ∀ᶠ v in cofinite, degreeOne v →
      ∀ P, NormalizedSatake N σ v P → e (π ((R).frob v)).val.trace = -P.coeff 1

theorem SatakeAttachment.traces (h : SatakeAttachment N p σ e ρ) : SatakeTraces N σ e ρ := by
  refine ⟨h.1,?_⟩
  filter_upwards [(Set.finite_singleton p).compl_mem_cofinite,
    FiniteIdeles.support ((data F).δ (Units.mk0 (2:F) two_ne_zero))] with v ne odd
  intro _ P sat
  rw [← (h.2 v ne odd P sat).2,Matrix.charpoly_fin_two]
  simp [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_X_pow]

include J in
theorem SatakeAttachment.trace_eq [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (h : SatakeAttachment Z.norms p σ e ρ) (m : SatakeTraces Z.norms σ e π)
    (g : Galois F) : (π g).val.trace = (ρ g).val.trace := by
  refine traces_of_degree_one h.1 m.1 ?_ g
  filter_upwards [NormalizedSatake.cofinite_unique J sm ad ir p,h.traces.2,m.2]
    with v data hρ hπ
  obtain ⟨P,hP,_⟩ := data.2.2
  intro deg
  exact e.injective ((hπ deg P hP).trans (hρ deg P hP).symm)

end
end ACSP.LocalGroups
