import ACSP.GeometricAtTwo
import ACSP.PlaceEigenfactor

/-! # Transfer at a place above two on complex cuspidal constituents -/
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


variable {T : Type} [Group T] [TopologicalSpace T] (chart : T ≃ₜ* L.G r)
    (localType : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y], (T →* Y ≃ₗ[ℂ] Y) → Prop)
    (condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop)
open ClassSet.Neighbor

def ComplexAtPlace : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent Γ₀ W),
    let π := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible π → (∀ u y, π (J.points.scalar u) y = y) →
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
      (δ : T →* Y ≃ₗ[ℂ] Y), Smooth δ → Admissible δ → (∀ S, Stable δ S → S ≠ ⊥ → S = ⊤) →
      IsTensorFactor (Place.factor (L := L) ⟨r,chart⟩) π δ → localType δ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ w : Pl, w ≠ r → AwayFromTwo w → ∀ Q, NormalizedSatake P.norms π w Q →
          (arithmeticPrimes F).SphericalFormula w ι ρ Q) ∧
        condition (ρ.comp ((Rec).decomposition r))

set_option maxHeartbeats 3400000
theorem ComplexAtPlace.geometric (hd : B.definite) (law : B.NormTheorem)
    (input : ComplexAtPlace J ι chart localType condition)
    (test : ∀ {X Y : Type} [AddCommGroup X] [Module K₂ X] [AddCommGroup Y] [Module ℂ Y]
      (τ : L.H →* X ≃ₗ[K₂] X) (x : X),
      (∀ g ∈ U.U, τ ((L.factor r).incl g) x = x) →
      (B.divisionAt r → NormVector (P := P) r τ x) →
      ∀ δ : T →* Y ≃ₗ[ℂ] Y, (∀ S, Stable δ S → S ≠ ⊥ → S = ⊤) →
      ∀ y : Y, y ≠ 0 →
      (∀ g (a : K₂), τ ((L.factor r).incl (chart g)) x = a • x → δ g y = ι a • y) →
        localType δ) :
    GeometricAtTwo J U ι condition := by
  intro X _ _ _ τ _ _ ir inf M cen vec
  obtain ⟨x,nx,fix,norm⟩ := vec
  let c := M.constituent inf ir
  let π := realizedComplex J M ir inf
  let O : Occurrence J.points.diagonal.range π :=
    ⟨M.space,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have ad := O.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r)
  have sc (u) (y : M.space) : π (J.points.scalar u) y = y := by
    obtain ⟨y,z,eq⟩ := y
    apply Subtype.ext
    change regular L.H ℂ _ y = y
    rw [← eq,← M.translate,cen]
  let p : Place L T := ⟨r,chart⟩
  let z : M.space := ⟨M.forms x,x,rfl⟩
  have nz : z ≠ 0 := fun h => nx (M.inj ((congrArg Subtype.val h).trans (map_zero M.forms).symm))
  obtain ⟨Y,_,_,nt,δ,sm,adm,irr,fac,y,ny,act⟩ :=
    p.eigenfactor π O.smooth_target ad (restrict_simple c.stable c.simple) nz
  have typ : localType δ := by
    refine test τ x fix norm δ irr y ny ?_
    intro g a h
    apply act
    apply Subtype.ext
    change regular L.H ℂ ((L.factor r).incl (chart g)) (M.forms x) = ι a • M.forms x
    rw [← M.translate,h,map_smulₛₗ]
    rfl
  obtain ⟨ρ,ct,sat,loc⟩ := input M.space c ad sc δ sm adm irr fac typ
  exact ⟨ρ,⟨ct,sat⟩,loc⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
