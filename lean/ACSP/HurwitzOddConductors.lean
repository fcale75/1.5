import ACSP.HilbertAuxiliaryTransfer
import ACSP.ParitySatake

/-! # A conductor comparison at odd places only

The two local factors are compared using their newvectors. Nothing
about the representation at a prime above 2 is needed here.
-/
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
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
variable {J} {ll : Correspondence F} {a : Conductors F}
    {ι : K₂ ≃+* ℂ} {forms : Set (FiniteFactors F)}

set_option maxHeartbeats 5300000 in
theorem OddSplitJL.conductors (jl : OddSplitJL J forms)
    (sph : PrincipalParameter ll) (nv : NewvectorLevels forms a)
    (attach : HilbertWithConductors forms ll a ι)
    (hd : B.definite) (law : B.NormTheorem) (d : Fin 3 → Fˣ) :
    SplitConductors d J := by
  intro v ok
  refine ⟨ι,?_⟩
  intro X _ _ τ inf M _ _ ir T _ _ _ δ _ _ irr fac
  obtain ⟨ad,Y,add,modY,nt,η,sm,adm,simple,tensor,u,bij,act⟩ :=
    second_factor J d ι M ir inf hd law ok.2.some δ irr fac
  let c := M.constituent inf ir
  obtain ⟨ω,lc,fin,rat,sc⟩ := constituent_character J hd law v M.space c ad
  obtain ⟨π,mem,split⟩ := jl M.space c ad ω lc fin rat sc
  obtain ⟨ρ,ct,comp⟩ := attach π mem
  have good := (awayFromTwo_iff v).mpr ok.1
  have irr' := restrict_simple c.stable c.simple
  obtain ⟨i,inter⟩ := (split v good).localFactor irr' ok.2.some.δ tensor simple
  have lev := newvectorConductor.change (e := RingEquiv.refl ℂ)
    i.toLinearMap i.bijective inter (a v (π v))
  have geom : GeometricSatake J ι M ir inf v ρ := by
    refine ⟨ct,?_⟩
    intro w _ away _ sat
    exact ((split w away).spherical irr' sph (comp w away).1).formula
      (smooth_constituent c) ad irr' away sat
  refine ⟨_,geom.arithmetic J ι M ir inf,a v (π v),(comp v good).2.dual,?_⟩
  exact (newvectorConductor.change u bij act _).mpr (lev.mpr (nv π mem v good))

end
end ACSP.LocalGroups
