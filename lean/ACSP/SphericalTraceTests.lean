import ACSP.FiniteTracePrecision
import ACSP.TraceAtPrimes

/-! # Recovering the spherical polynomial and trivial inertia at all primes simultaneously -/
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


namespace TracePrecision
local notation "O" => order (PadicAlgCl 2)

open Polynomial

/-- At each place separately one may use unrelated class functions
for different precisions. The second Frobenius power tests the determinant. -/
def Tests (N : Norms (F := F) L) (p : Pl) (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ v : Pl, v ≠ p → AwayFromTwo v →
    ∀ P, NormalizedSatake N σ v P →
      ∃ a b : O, P = Polynomial.X^2 - C (e a.val) * Polynomial.X + C (e b.val) ∧
        ∀ n : ℕ, ∃ T : Galois F → Residue n, Interpolates N σ e n T ∧
          (∀ i ∈ (R).inertia v, ∀ g, T (i*g) = T g) ∧
          T ((R).frob v) = reduce n a ∧
          T (((R).frob v)^2) = reduce n (a^2 - 2*b)

omit [NumberField F] in
theorem power_trace (M : Hecke.IntegralModel ρ) (g : Galois F) :
    (M.τ (g^2)).val.trace = (M.τ g).val.trace^2 - 2 * (M.τ g).val.det := by
  rw [map_pow,Units.val_pow_eq_pow_val,Hecke.Wild.twice_det,sub_sub_cancel]

theorem tests (h : SatakeAttachment Z.norms p σ e ρ) : Tests Z.norms p σ e := by
  let M := Hecke.integralModel ρ h.1
  intro v ne odd P hp
  obtain ⟨ker,poly⟩ := h.2 v ne odd P hp
  let g := (R).frob v
  refine ⟨(M.τ g).val.trace,(M.τ g).val.det,?_,fun n => ⟨value n M,
    interpolates n M h.traces,?_,rfl,?_⟩⟩
  · rw [← poly,M.trace,M.det,charpoly_fin_two]
    simp [g]
  · intro i hi x
    rw [← M.kernel] at ker
    unfold value
    rw [map_mul,MonoidHom.mem_ker.mp (ker hi),one_mul]
  · unfold value
    rw [power_trace]

include J in
set_option maxHeartbeats 1200000 in
theorem attach [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (sat : SatakeTraces Z.norms σ e ρ) (h : Tests Z.norms p σ e) :
    ∃ π, SatakeAttachment Z.norms p σ e π := by
  let M := Hecke.integralModel ρ sat.1
  obtain ⟨π,ct,tr,ker⟩ := TwoLines.maximal_trace_kernel ρ sat.1
  refine ⟨π,ct,?_⟩
  intro v ne odd P hp
  obtain ⟨a,b,poly,eval⟩ := h v ne odd P hp
  have all (n : ℕ) :
      (∀ i ∈ (R).inertia v, ∀ g, value n M (i*g) = value n M g) ∧
      value n M ((R).frob v) = reduce n a ∧
      value n M (((R).frob v)^2) = reduce n (a^2 - 2*b) := by
    obtain ⟨T,ht,eq⟩ := eval n
    rwa [determine J n M sm ad ir sat ht p] at eq
  constructor
  · intro i hi
    apply MonoidHom.mem_ker.mpr
    apply ker
    intro g
    rw [← M.trace,← M.trace]
    exact congrArg Subtype.val (separate (fun n => (all n).1 i hi g))
  let g := (R).frob v
  have t : (M.τ g).val.trace = a := separate fun n => (all n).2.1
  have t₂ : (M.τ (g^2)).val.trace = a^2 - 2*b := separate fun n => (all n).2.2
  rw [power_trace,t] at t₂
  have d : (M.τ g).val.det = b := mul_left_cancel₀ two_ne_zero (sub_right_inj.mp t₂)
  have same := FiniteIdeles.det_of_traces tr (x := 1) (by
    rw [map_one,Units.val_one,trace_fin_two]
    simp) g
  rw [poly,← t,← d,M.trace,M.det,charpoly_fin_two,tr,same]
  simp [g]

end TracePrecision
end
end ACSP.LocalGroups
