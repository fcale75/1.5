import ACSP.ComplexAtPlace
import ACSP.GeometricParity

/-! # The two local possibilities needed at a place above two

In the split case the local tensor factor is spherical. In the
division case it is a single unramified quadratic norm character,
possibly trivial. -/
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


variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
open LocalGroups

def sphericalTwo (r : Pl) (δ : GL (Fin 2) (r.adicCompletion F) →* Y ≃ₗ[ℂ] Y) : Prop :=
  ∃ y : Y, y ≠ 0 ∧ ∀ g, integralGL (r.adicCompletionIntegers F).toSubring g → δ g y = y

def normCharacterTwo (r : Pl) (δ : L.G r →* Y ≃ₗ[ℂ] Y) : Prop :=
  finrank ℂ Y = 1 ∧ ∃ χ : (r.adicCompletion F)ˣ →* ℂˣ,
    (∀ u ∈ localUnits r, χ u = 1) ∧ (∀ u, χ u ^ 2 = 1) ∧
    ∀ g y, δ g y = (χ (P.norms.n r g)).val • y

set_option maxHeartbeats 4000000

theorem normCharacterTwo.of_line (δ : L.G r →* Y ≃ₗ[ℂ] Y)
    (ir : ∀ S, Stable δ S → S ≠ ⊥ → S = ⊤)
    (y : Y) (ny : y ≠ 0) (χ : (r.adicCompletion F)ˣ →* K₂ˣ)
    (units : ∀ u ∈ localUnits r, χ u = 1) (sq : ∀ u, χ u ^ 2 = 1)
    (h : ∀ g, δ g y = ι (χ (P.norms.n r g)).val • y) :
    normCharacterTwo (P := P) r δ := by
  let S := Submodule.span ℂ {y}
  have stable : Stable δ S := by
    intro g z hz
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,h]
    exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span (Set.mem_singleton y)))
  have top : S = ⊤ := ir S stable ((Submodule.ne_bot_iff _).mpr
    ⟨y,Submodule.subset_span (Set.mem_singleton y),ny⟩)
  let e := Units.map ι.toMonoidHom
  refine ⟨?_,e.comp χ,fun u hu => (congrArg e (units u hu)).trans (map_one e),?_,?_⟩
  · have dim : finrank ℂ S = 1 := finrank_span_singleton ny
    rwa [top,finrank_top] at dim
  · intro u
    rw [MonoidHom.comp_apply,← map_pow,sq,map_one]
  intro g z
  have hz : z ∈ S := by rw [top]; trivial
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul,h,smul_comm b]
  rfl

variable (two : (2 : 𝓞 F) ∈ r.asIdeal)

theorem sphericalTwo.geometric (hd : B.definite) (law : B.NormTheorem)
    (s : B.completed r ≃ₐ[r.adicCompletion F] SplitUnitary.Two (r.adicCompletion F))
    (adj : ∀ x, s (star x) = adjugate (s x))
    (input : ComplexAtPlace J ι (SplitReduction.chart J s).symm (sphericalTwo r)
      (fun ρ => LocalLattices r (dualTwo.comp ρ))) :
    GeometricAtTwo J (SplitReduction.atReduction J s adj two) ι
      (fun ρ => LocalLattices r (dualTwo.comp ρ)) := by
  refine ComplexAtPlace.geometric J _ ι _ _ _ hd law input ?_
  intro X Y _ _ _ _ τ x fix _ δ _ y ny act
  refine ⟨y,ny,fun g hg => ?_⟩
  have mem : (SplitReduction.chart J s).symm g ∈ (SplitReduction.atReduction J s adj two).U := by
    change SplitReduction.chart J s ((SplitReduction.chart J s).symm g) ∈
      fullGL (O := (r.adicCompletionIntegers F).toSubring) (Valued.isOpen_integer _)
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact integralGL.iff_units.mp hg
  simpa using act g 1 (by rw [one_smul]; exact fix _ mem)

theorem normCharacterTwo.geometric (hd : B.definite) (law : B.NormTheorem)
    (dv : B.divisionAt r)
    (input : ComplexAtPlace J ι (ContinuousMulEquiv.refl (L.G r))
      (normCharacterTwo (P := P) r) TwoLines.Period.steinberg) :
    GeometricAtTwo J (DivisionReduction.atReduction J dv two) ι TwoLines.Period.steinberg := by
  refine ComplexAtPlace.geometric J _ ι _ _ _ hd law input ?_
  intro X Y _ _ _ _ τ x _ norm δ ir y ny act
  obtain ⟨χ,units,sq,h⟩ := norm dv
  exact normCharacterTwo.of_line ι δ ir y ny χ units sq (fun g => act g _ (h g))

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
