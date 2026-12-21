import ACSP.HilbertSteinberg

/-! # Galois representations at the place above two -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open QuadraticForms
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

open Arithmetic.FiniteIsometries.AtOdd

open ClassSet.Neighbor

def HilbertAtTwo (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (ι : K₂ ≃+* ℂ) (r : Pl) : Prop :=
  ∀ π ∈ forms, ∃ ρ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ w : Pl, AwayFromTwo w → (ll w (π w)).matchesGalois ι ρ) ∧
    let T := ρ.comp ((quadraticReciprocity F).decomposition r)
    ((π r).spherical → LocalLattices r (LocalInertia.dualTwo.comp T)) ∧
    ((π r).special → TwoLines.Period.steinberg T)

variable {J} {r : HeightOneSpectrum (𝓞 F)} {forms : Set (FiniteFactors F)}
    {jl : ParityDivisionJL L r} {ll : Correspondence F} {a : Conductors F}
    {ι : K₂ ≃+* ℂ}

set_option maxHeartbeats 5600000
theorem ParityJL.trivial (h : ParityJL J r forms jl) :
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    (∀ u x, σ (J.points.scalar u) x = x) →
    ∃ π ∈ forms, (∀ v : Pl, AwayFromTwo v → splitTransfer J σ (π v)) ∧
      splitTransfer J σ (π r) ∧
      (B.divisionAt r → ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
        (η : L.G r →* Y ≃ₗ[ℂ] Y), Smooth η → Admissible η →
        (∀ S, Stable η S → S ≠ ⊥ → S = ⊤) →
        IsTensorFactor (Place.factor (L := L) ⟨r,ContinuousMulEquiv.refl (L.G r)⟩) σ η →
        jl η (π r)) := by
  intro W c σ ad cen
  exact h W c ad 1 (IsLocallyConstant.const 1)
    ((Set.finite_singleton (1 : ℂˣ)).subset (by rintro _ ⟨_,rfl⟩; rfl))
    (fun _ => rfl) (fun u x => (cen u x).trans (one_smul ℂ x).symm)

theorem ParityJL.parity (h : ParityJL J r forms jl)
    (sph : PrincipalParameter ll) (ram : PrincipalInertia ll)
    (nv : NewvectorLevels forms a) (attach : HilbertWithConductors forms ll a ι)
    (norms : NormToSpecial Z r jl) (atTwo : HilbertAtTwo forms ll ι r) :
    parityWD J r := by
  refine ⟨ι,h.odd.auxiliary sph ram nv attach,?_,?_⟩
  · intro s _ W c σ ad cen Y _ _ _ η sm adm irr fac typ
    obtain ⟨π,m,split,atR,_⟩ := h.trivial W c ad cen
    obtain ⟨ρ,ct,comp,sp,_⟩ := atTwo π m
    have ir := restrict_simple c.stable c.simple
    obtain ⟨u,act⟩ := atR.localFactor ir s fac irr
    refine ⟨ρ,ct,fun w _ hw => (split w hw).spherical ir sph (comp w hw),sp ?_⟩
    obtain ⟨y,ny,fix⟩ := typ
    exact ⟨u y,fun e => ny (u.injective (e.trans (map_zero u).symm)),
      fun g hg => (act g y).symm.trans (congrArg u (fix g hg))⟩
  intro div W c σ ad cen Y _ _ _ η sm adm irr fac typ
  obtain ⟨π,m,split,_,atR⟩ := h.trivial W c ad cen
  obtain ⟨ρ,ct,comp,_,st⟩ := atTwo π m
  have ir := restrict_simple c.stable c.simple
  exact ⟨ρ,ct,fun w _ hw => (split w hw).spherical ir sph (comp w hw),
    st (norms η _ (atR div η sm adm irr fac) typ)⟩

end
end ACSP.LocalGroups
