import ACSP.ComplexHecke

/-! # Galois input for complex quaternionic forms in the odd ramification argument -/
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


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}




variable (P : Points B N)

/-- Only infinite-dimensional irreducible spaces of complex forms are needed.
At the odd division place it suffices to know that tame representations
give a single nonzero form fixed by the principal units. -/
def ComplexGalois (r : L.Place Dˣ) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ W : Submodule ℂ (L.H → ℂ), ComplexConstituent P.diagonal.range W →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ f ∈ W, ∀ u y, f (y * P.scalar u) = (χ u).val * f y) →
    (∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧
      ∃ f ∈ W, ∃ y, f (y * r.factor.incl d) ≠ f y) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ v : Pl, v ≠ r.v → AwayFromTwo v → ComplexHecke N e W ρ v) ∧
      ((R).wild r.v ≤ ρ.ker →
        ∃ f ∈ W, f ≠ 0 ∧ ∀ d ∈ principalUnits D, ∀ y, f (y * r.factor.incl d) = f y)

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z) {e : K₂ ≃+* ℂ}

theorem ComplexGalois.tame (normD : ∀ x, ‖x‖ = C.absolute x)
    (forms : ComplexGalois J.points r e) : TameAttachment (r := r) C J e := by
  intro X add mod σ inf M sm ad irr χ rat moved
  have mv : ∃ d ∈ principalUnits D, r.localNorm Z.norms d = 1 ∧
      ∃ f ∈ M.space, ∃ y, f (y * r.factor.incl d) ≠ f y := by
    obtain ⟨d,hd,n,neq⟩ := moved
    refine ⟨d,hd,n,?_⟩
    by_contra! fix
    apply neq
    apply LinearEquiv.ext
    intro x
    exact M.fixed_iff.mpr (fix (M.forms x) ⟨x,rfl⟩)
  obtain ⟨ρ,ct,good,tame⟩ := forms M.space (M.constituent inf irr) χ.χ χ.smooth χ.finite rat
    (by rintro _ ⟨x,rfl⟩ u y; exact χ.scalar u x y) mv
  refine ⟨ρ,ct,fun v ne odd => ComplexHecke.spherical M sm ad irr ne odd (good v ne odd),?_⟩
  intro h
  obtain ⟨_,⟨x,rfl⟩,nx,fix⟩ := tame h
  refine ⟨le_rfl,x,fun hx => nx (by rw [hx,map_zero]),?_⟩
  rintro d ⟨j,hj,pos⟩
  apply M.fixed_iff.mpr
  apply fix
  change ‖d.val - 1‖ < 1
  rw [← norm_one (α := D),← reduced_lt C normD,hj,show C.nrd 1 = 1 by simp [nrd],
    map_one,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  have hpos : 0 < j := by exact_mod_cast (show (0:ℚ) < j by linarith)
  omega

end
end ACSP.LocalGroups
