import ACSP.SwanAtPrimes

/-! # Comparing Swan exponents through a common residual Galois representation -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Matrix QuadraticForms LocalInertia
open Hecke Hecke.Wild OddDivision Arithmetic.FiniteIsometries Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {s : ℕ}
local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
local notation "R" => quadraticReciprocity F
variable {ρ τ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

/-- A representation in characteristic zero and its integral reduction have
the same Swan exponent. This applies to any choice of stable lattice. -/
theorem model_swan_iff {k : Type} [Field k] [CharP k 2] (π : O →+* k)
    (M : IntegralModel ρ) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    Swan (ρ.comp ((R).decomposition v)) s ↔ Swan ((M.modRep π).comp ((R).decomposition v)) s :=
  ReductionAtPrimes.swan_iff (π := π) (Eventually.of_forall fun _ _ => M.reduces π _)
    ct (M.modRep_lc π) odd

theorem degree_one_swan_iff
    (eq : ∀ᶠ q in cofinite, AtOdd.degreeOne q →
      ResiduallyEqual (ρ ((R).frob q)) (τ ((R).frob q)))
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (τ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    Swan (ρ.comp ((R).decomposition v)) s ↔ Swan (τ.comp ((R).decomposition v)) s := by
  let k := IsLocalRing.ResidueField (integers K)
  have : CharP k 2 := residue_char (padic_small 2)
  let π : O →+* k := IsLocalRing.residue (integers K)
  let M := integralModel τ cs
  let L := integralModel ρ ct
  have comp {x y : K} {b c : k} (a : Reduces π x b) (d : Reduces π y c)
      (lt : ‖x-y‖ < 1) : Reduces π x c := by
    obtain ⟨u,rfl,_⟩ := a
    obtain ⟨w,rfl,rfl⟩ := d
    refine ⟨u,rfl,sub_eq_zero.mp ?_⟩
    rw [← map_sub]
    exact small_residue (x := (u-w : O)) lt
  have red : ReductionAtPrimes π ρ (M.modRep π) := by
    filter_upwards [eq] with q h
    intro hv
    have a := L.reduces π ((R).frob q)
    have d := M.reduces π ((R).frob q)
    exact ⟨comp a.1 d.1 (h hv).1,comp a.2 d.2 (h hv).2⟩
  exact (red.swan_iff ct (M.modRep_lc π) odd).trans (model_swan_iff π M cs odd).symm

end
end ACSP.FiniteIdeles

namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Filter Matrix QuadraticForms LocalInertia
open Hecke OddDivision FiniteIdeles Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "k₂" => AlgebraicClosure (ZMod 2)
variable {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

/-- An upper bound using an independently supplied representation over
the algebraic closure of F₂, specified by its good Frobenius polynomials. -/
def ModTwoConductor (v : HeightOneSpectrum (𝓞 F)) (ρ : Galois F →* GL (Fin 2) K)
    (a : ℕ) : Prop :=
  ∃ (π : order K →+* k₂) (σ : Galois F →* GL (Fin 2) k₂) (s : ℕ),
    IsLocallyConstant σ ∧ ReductionAtPrimes π ρ σ ∧
    Swan (σ.comp ((R).decomposition v)) s ∧ a ≤ 2+s

theorem modTwoConductor_iff
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    ModTwoConductor v ρ a ↔ ∃ s, Swan (ρ.comp ((R).decomposition v)) s ∧ a ≤ 2+s := by
  constructor
  · rintro ⟨π,σ,s,lc,eq,h,b⟩
    exact ⟨s,(eq.swan_iff ct lc odd).mpr h,b⟩
  rintro ⟨s,h,b⟩
  obtain ⟨π,_⟩ := padic_reduction 2
  let M := integralModel ρ ct
  exact ⟨π,M.modRep π,s,M.modRep_lc π,Eventually.of_forall (fun _ _ => M.reduces π _),
    (model_swan_iff π M ct odd).mp h,b⟩

theorem ModTwoConductor.residual (h : ModTwoConductor v ρ a)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (odd : (2 : 𝓞 F) ∉ v.asIdeal) : ResidualConductor v ρ a := by
  obtain ⟨s,sw,le⟩ := (modTwoConductor_iff ct odd).mp h
  exact ⟨_,s,sw.restrict_wild,le,fun g => by simp [ResiduallyEqual]⟩

end
end ACSP.LocalGroups
