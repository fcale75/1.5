import ACSP.ComplexInduction
import ACSP.TensorFactorRigidity

/-! # A single normalized local factor suffices at a spherical prime

Pull evaluation at the identity back along an intertwining isomorphism.
Only the tested realization has to supply a fixed vector. -/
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

namespace HeckeDataAt
variable {v : HeightOneSpectrum (𝓞 F)} {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)
    (h : HeckeDataAt p)

def oneEuler (N : Norms (F := F) L) (v : Pl) : Prop :=
  Nonempty (Standard L v (N.n v)) →
  (∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) →
  v ∈ h.good ∧ ∃ (M : Standard L v (N.n v))
    (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : Nontrivial Y)
    (τ : L.G v →* Y ≃ₗ[ℂ] Y), (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) ∧
    IsTensorFactor (L.factor v) σ τ ∧
    ∃ (s : ℂˣ) (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ),
      s.val ^ 2 = (v.asIdeal.absNorm : ℂ) ∧ ComplexInduction (N := N) M τ s χ ξ ∧
      ∃ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) ∧
        h.polynomial v = (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
          (Polynomial.X - Polynomial.C (s.val * (ξ a).val))

variable {h σ}

include J in
theorem oneEuler.all_choices (odd : AwayFromTwo v)
    (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (one : h.oneEuler σ Z.norms v) : h.splitEuler σ Z.norms v := by
  intro M' Y' _ _ _ υ _ _ iu fac' ex T'
  obtain ⟨x,hx,nx⟩ := ex
  obtain ⟨i,_,left,act,_⟩ := fac'.summand
  have sp : ∃ y : X, y ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) y = y :=
    ⟨i x,fun z => nx (left.injective (z.trans (map_zero i).symm)),
      fun g hg => (act g x).trans (congrArg i (hx g hg))⟩
  obtain ⟨good,M,Y,add,modY,nt,τ,it,fac,s,χ,ξ,sq,ind,π,hπ,pol⟩ := one ⟨M'⟩ sp
  obtain ⟨T,hα,hβ⟩ := ComplexInduction.roots (N := Z.norms) M ind sq π hπ
  obtain ⟨e,he⟩ := fac'.equivalent fac ir iu it
  have nz : T.f.comp e.toLinearMap ≠ 0 := by
    intro zero
    apply T.nz
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun zero z
  let U : BorelTest M.chart.toMonoidHom υ :=
    ⟨T.f.comp e.toLinearMap,nz,T.α,T.β,by
      intro g a b z ha hb y
      change T.f (e (υ (M.chart g) y)) = _
      rw [he]
      exact T.upper g a b z ha hb (e y)⟩
  refine ⟨good,fun a ha => ?_⟩
  rw [pol,← hα,← hβ]
  exact M.same_polynomial π hπ M' U T' iu J odd nx hx a ha

end HeckeDataAt
end
end ACSP.LocalGroups
