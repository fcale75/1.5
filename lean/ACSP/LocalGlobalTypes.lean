import ACSP.SphericalHalfTwist
import ACSP.SatakeWildComparison
import ACSP.TensorFactorRigidity

/-! # Local-global compatibility on a single realization at the division place

The comparison need only give one model of the local representation.
The inertial type can then be transported to any other realization. -/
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

open Arithmetic.FiniteIsometries
variable (T : DivisionTypes r.v D) (e : K₂ ≃+* ℂ)

def equivalentTypes {v : Pl} (S : DivisionTypes v D) : DivisionTypes v D :=
  fun {E} _ _ _ τ η =>
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : FiniteDimensional ℂ Y)
      (_ : Nontrivial Y) (υ : Dˣ →* Y ≃ₗ[ℂ] Y),
      Smooth υ ∧ (∀ V, Stable υ V → V ≠ ⊥ → V = ⊤) ∧ S υ η ∧
      ∃ i : E ≃ₗ[ℂ] Y, ∀ g x, i (τ g x) = υ g (i x)

theorem TameTypes.equivalent {v : Pl} {S : DivisionTypes v D} (h : TameTypes v S) :
    TameTypes v (equivalentTypes S) := by
  rintro E _ _ _ _ τ _ _ η ⟨Y,_,_,_,_,υ,sm,ir,t,i,act⟩ trivial
  obtain ⟨z,nz,fixed⟩ := h υ sm ir η t trivial
  refine ⟨i.symm z, by simpa using nz, fun d hd => i.injective ?_⟩
  rw [act,i.apply_symm_apply,fixed d hd]

def LocalGlobalTypes : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ v : Pl, v ≠ r.v → AwayFromTwo v → sphericalWD J σ e ρ v) ∧
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : FiniteDimensional ℂ Y)
        (_ : Nontrivial Y) (υ : Dˣ →* Y ≃ₗ[ℂ] Y),
        Smooth υ ∧ (∀ V, Stable υ V → V ≠ ⊥ → V = ⊤) ∧ IsTensorFactor r.factor σ υ ∧
        ∃ (η : inertia (r.v.adicCompletion F) →* GL (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
          T υ η ∧ Finite η.range ∧ InertiaFormula e ((arithmeticPrimes F).onInertia r.v ρ) η N

set_option maxHeartbeats 3000000
theorem LocalGlobalTypes.attachment (h : LocalGlobalTypes (r:=r) J T e) :
    TypeAttachment (r:=r) J (equivalentTypes T) e := by
  intro W c σ ad χ sm fc rat sc E _ _ _ _ τ sn ir fac
  obtain ⟨ρ,ct,sph,Y,add,mod,fd,nt,υ,su,iu,fu,η,N,t,fin,wd⟩ := h W c ad χ sm fc rat sc
  have irr := restrict_simple c.stable c.simple
  exact ⟨ρ,ct,fun v ne odd _ sat => (sph v ne odd).formula (smooth_constituent c) ad irr odd sat,
    η,N,⟨Y,add,mod,fd,nt,υ,su,iu,t,fac.equivalent fu irr ir iu⟩,fin,wd⟩

end
end ACSP.LocalGroups
