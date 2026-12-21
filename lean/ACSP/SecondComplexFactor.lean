import ACSP.TensorFactorScalars
import ACSP.SecondLineChange
import ACSP.ComplexAtPlace

/-! # Transporting the prescribed factor to the complex automorphic realization -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


local notation "Rec" => QuadraticForms.quadraticReciprocity F

open GLTwo


variable (ι : PadicAlgCl 2 ≃+* ℂ)

open LocalGroups Weil
variable {X : Type} [AddCommGroup X] [Module K₂ X] {τ : L.H →* X ≃ₗ[K₂] X}
    (M : ClassSet.Realization J.points.diagonal.range τ ι) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (inf : ¬ FiniteDimensional K₂ X)
    {π : Galois F →* GL (Fin 2) K₂}

open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra


set_option maxHeartbeats 4800000
open ClassSet.Neighbor
include ir in
theorem second_factor (hd : B.definite) (law : B.NormTheorem) (c : Integral B v)
    {T : Type} [AddCommGroup T] [Module K₂ T] [Nontrivial T]
    (δ : GL (Fin 2) Kᵥ →* T ≃ₗ[K₂] T)
    (irr : ∀ S, Stable δ S → S ≠ ⊥ → S = ⊤)
    (fac : IsTensorFactor (secondGL c d J).factor τ δ) :
    let π := realizedComplex J M ir inf
    Admissible π ∧
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : Nontrivial Y)
      (η : GL (Fin 2) Kᵥ →* Y ≃ₗ[ℂ] Y), Smooth η ∧ Admissible η ∧
      (∀ S, Stable η S → S ≠ ⊥ → S = ⊤) ∧ IsTensorFactor (untwistedPlace J c).factor π η ∧
      ∃ u : T →ₛₗ[ι.toRingHom] Y, Function.Bijective u ∧ ∀ g y, u (δ g y) = η g (u y) := by
  intro π
  let C := M.constituent inf ir
  let O : Occurrence J.points.diagonal.range π :=
    ⟨M.space,C.stable,C.left,C.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have ad := O.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U v)
  have : Nontrivial M.space := nontrivial_constituent C
  obtain ⟨x,nx⟩ := exists_ne (0 : M.space)
  obtain ⟨W,nt,η,sm,adm,simple,_,hη⟩ := (untwistedPlace J c).exists_factor π
    O.smooth_target ad (restrict_simple C.stable C.simple) nx
  refine ⟨ad,↥W,inferInstanceAs (AddCommGroup ↥W),inferInstanceAs (Module ℂ ↥W),nt,η,sm,adm,simple,hη,?_⟩
  obtain ⟨a,ha⟩ := secondGL_change J c d
  let l : X →ₛₗ[ι.toRingHom] M.space :=
    (M.forms.codRestrict M.space (fun z => ⟨z,rfl⟩)).comp (τ a).toLinearMap
  have sur : Function.Surjective l := by
    rintro ⟨_,y,rfl⟩
    exact ⟨(τ a).symm y,Subtype.ext (congrArg M.forms ((τ a).apply_symm_apply _))⟩
  refine fac.semilinear hη (e := ι) l sur ?_ ir irr simple
  intro g y
  apply Subtype.ext
  change M.forms (τ a (τ ((secondGL c d J).factor.incl g) y)) =
    regular L.H ℂ ((untwistedPlace J c).factor.incl g) (M.forms (τ a y))
  rw [← M.translate,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,ha]

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
