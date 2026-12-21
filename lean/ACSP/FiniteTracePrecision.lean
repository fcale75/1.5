import ACSP.SatakeWildComparison
import ACSP.ContinuousTraceKernel
import ACSP.IntegralModelReduction

/-! # Identifying a class function modulo any power of two by degree-one Frobenius traces -/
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
abbrev Residue (n : ℕ) := (O) ⧸ GaloisFamily.modulus (K₂) n
abbrev reduce (n : ℕ) := Ideal.Quotient.mk (GaloisFamily.modulus (K₂) n)

theorem separate {x y : O} (h : ∀ n : ℕ, reduce n x = reduce n y) : x = y := by
  have decay : ‖(2:K₂)‖ < 1 := by simpa only [Nat.cast_ofNat] using padic_small 2
  exact sub_eq_zero.mp (Hecke.separated decay _ fun n =>
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h n)))

variable (n : ℕ) (M : Hecke.IntegralModel ρ)

def value (g : Galois F) : Residue n := reduce n (M.τ g).val.trace

omit [NumberField F] in
theorem smooth : IsLocallyConstant (value n M) := by
  have ct : Continuous (fun g => (M.τ g).val.trace) := by
    simp only [trace_fin_two]
    exact (M.cont 0 0).add (M.cont 1 1)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have op := (open_multiples (pow_ne_zero n (two_ne_zero : (2:O) ≠ 0))).preimage
    (ct.sub (continuous_const (y := (M.τ x).val.trace)))
  have mem : x ∈ {g | (2:O)^n ∣ (M.τ g).val.trace - (M.τ x).val.trace} := by simp
  filter_upwards [op.mem_nhds mem] with g hg
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hg)

omit [NumberField F] in
theorem class_value {x y : Galois F} (h : IsConj x y) : value n M x = value n M y :=
  congrArg (reduce n) (Subtype.ext ((M.trace x).trans ((TwoLines.trace_eq
    (ρ.map_isConj h)).symm.trans (M.trace y).symm)))

/-- The exceptional primes may depend on the precision. -/
def Interpolates (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ)
    (n : ℕ) (T : Galois F → Residue n) : Prop :=
  IsLocallyConstant T ∧ (∀ x y, IsConj x y → T x = T y) ∧
    ∀ᶠ v in cofinite, degreeOne v → ∀ P, NormalizedSatake N σ v P →
      ∃ a : O, e a.val = -P.coeff 1 ∧ T ((R).frob v) = reduce n a

theorem interpolates (sat : SatakeTraces Z.norms σ e ρ) :
    Interpolates Z.norms σ e n (value n M) := by
  refine ⟨smooth n M,fun _ _ h => class_value n M h,?_⟩
  filter_upwards [sat.2] with v hv
  intro deg P hp
  exact ⟨_,(congrArg e (M.trace _)).trans (hv deg P hp),rfl⟩

include J in
theorem determine [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (sat : SatakeTraces Z.norms σ e ρ) {T : Galois F → Residue n}
    (h : Interpolates Z.norms σ e n T) (p : Pl) : T = value n M := by
  have agree : ∀ᶠ v in cofinite, degreeOne v → T ((R).frob v) = value n M ((R).frob v) := by
    filter_upwards [NormalizedSatake.cofinite_unique J sm ad ir p,sat.2,h.2.2] with v ex ht hv
    intro deg
    obtain ⟨P,hP,_⟩ := ex.2.2
    obtain ⟨a,ha,eq⟩ := hv deg P hP
    have same : a = (M.τ ((R).frob v)).val.trace := Subtype.ext (e.injective
      (ha.trans ((ht deg P hP).symm.trans (congrArg e (M.trace _).symm))))
    rw [eq,same]
    rfl
  funext g
  have near := (h.1.eventually_eq g).and ((smooth n M).eventually_eq g)
  have exc := (mem_cofinite.mp agree).image below
  obtain ⟨t,⟨v,hv,out,conj⟩,ht,hs⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  have same : T ((R).frob v) = value n M ((R).frob v) :=
    of_not_not fun bad => out ⟨v,fun a => bad (a hv),rfl⟩
  exact ht.symm.trans ((h.2.1 _ _ conj).trans (same.trans ((class_value n M conj).symm.trans hs)))

end TracePrecision
end
end ACSP.LocalGroups
