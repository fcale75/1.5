import ACSP.HilbertIwahoriCompatibility
import ACSP.HilbertParityTransfer

/-! # The two applications of compatibility at an Iwahori level

The Galois input is invoked only after the Iwahori vector has been
constructed on the transferred factor. -/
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

open TwoLines TwoLines.LatticeAtTwo

def parityFiltered (r : Pl) : Prop :=
  ∃ ι : PadicAlgCl 2 ≃+* ℂ, WDSplitAtOdd J ι ∧
    (∀ s : B.completed r ≃ₐ[r.adicCompletion F] SplitUnitary.Two (r.adicCompletion F),
      (∀ x, s (star x) = adjugate (s x)) →
        WDAtPlace J ι (SplitReduction.chart J s).symm (sphericalTwo r)
          (fun ρ => LocalLattices r (LocalInertia.dualTwo.comp ρ))) ∧
    (B.divisionAt r → WDAtPlace J ι (ContinuousMulEquiv.refl (L.G r))
      (normCharacterTwo (P := Z) r) NonzeroMonodromy)

variable {J} {r : HeightOneSpectrum (𝓞 F)} {forms : Set (FiniteFactors F)}
    {jl : ParityDivisionJL L r} {ll : Correspondence F} {a : Conductors F}
    {ι : K₂ ≃+* ℂ}

set_option maxHeartbeats 5600000
theorem ParityJL.filtered (h : ParityJL J r forms jl)
    (sph : PrincipalParameter ll) (ram : PrincipalInertia ll)
    (nv : NewvectorLevels forms a) (attach : HilbertWithConductors forms ll a ι)
    (norms : NormToSpecial Z r jl) (special : SteinbergParameter ll)
    {C : CrystallineInterval (Galois (r.adicCompletion F))}
    {D : SemistableModule (r.adicCompletion F)}
    (dual : C.duality) (liu : Liu (integralGalois r) C) (ff : D.fullyFaithful)
    (atTwo : IwahoriCompatibility forms ll ι r C D) : parityFiltered J r := by
  refine ⟨ι,h.odd.auxiliary sph ram nv attach,?_,?_⟩
  · intro s _ W c σ ad cen Y _ _ _ η sm adm irr fac typ
    obtain ⟨π,m,split,atR,_⟩ := h.trivial W c ad cen
    have ir := restrict_simple c.stable c.simple
    obtain ⟨u,act⟩ := atR.localFactor ir s fac irr
    obtain ⟨y,ny,fix⟩ := typ
    have good : (π r).spherical :=
      ⟨u y,fun e => ny (u.injective (e.trans (map_zero u).symm)),
        fun g hg => (act g y).symm.trans (congrArg u (fix g hg))⟩
    obtain ⟨ρ,ct,comp,sp,_⟩ := atTwo π m good.iwahori
    exact ⟨ρ,ct,fun w _ hw => (split w hw).spherical ir sph (comp w hw).matches,
      crystalline01.lattices C liu dual _ (sp good)⟩
  intro div W c σ ad cen Y _ _ _ η sm adm irr fac typ
  obtain ⟨π,m,split,_,atR⟩ := h.trivial W c ad cen
  have st := norms η _ (atR div η sm adm irr fac) typ
  obtain ⟨ρ,ct,comp,_,mono⟩ := atTwo π m st.iwahori
  have ir := restrict_simple c.stable c.simple
  exact ⟨ρ,ct,fun w _ hw => (split w hw).spherical ir sph (comp w hw).matches,
    mono.nonzero ff (special r _ st)⟩

end
end ACSP.LocalGroups
