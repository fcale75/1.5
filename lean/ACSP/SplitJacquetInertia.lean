import ACSP.PrincipalInertialTrace

/-! # One local comparison at an odd split place

In addition to conductor equality, ask only for the inertial trace
when a degree-one place has a character in the Jacquet module. -/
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

def SplitAttachment : Prop :=
  ∀ (v : Pl) (ok : regularAt B v),
    ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (τ : L.H →* X ≃ₗ[K₂] X)
      (inf : ¬ FiniteDimensional K₂ X) (M : ClassSet.Realization J.points.diagonal.range τ ι),
      Smooth τ → Admissible τ → ∀ ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤,
      ∀ {T : Type} [AddCommGroup T] [Module K₂ T] [Nontrivial T]
        (δ : GL (Fin 2) (v.adicCompletion F) →* T ≃ₗ[K₂] T),
        Smooth δ → Admissible δ → (∀ W, Stable δ W → W ≠ ⊥ → W = ⊤) →
        IsTensorFactor (secondGL ok.2.some d J).factor τ δ →
        ∃ ρ, SatakeAttachment P.norms v (realizedComplex J M ir inf) ι ρ ∧
          (∃ a, ArtinAt v ρ a ∧ newvectorConductor δ a) ∧
          (degreeOne v → (∀ u y, τ (J.points.scalar u) y = y) →
            ∀ χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ, IsLocallyConstant χ →
            ∀ b : T →ₗ[K₂] K₂, b ≠ 0 →
              (∀ u ∈ upperOnes (Fin 2) (v.adicCompletion F), ∀ y, b (δ u y) = b y) →
              (∀ t y, b (δ (diagGL t) y) = (χ t).val * b y) → InertialValues v χ ρ)

theorem SplitAttachment.conductors (h : SplitAttachment J d ι) : SplitConductors d J := by
  intro v ok
  refine ⟨ι,?_⟩
  intro X _ _ τ inf M sm ad ir T _ _ _ δ sn adm irr fac
  obtain ⟨ρ,sat,cond,_⟩ := h v ok τ inf M sm ad ir δ sn adm irr fac
  exact ⟨ρ,sat,cond⟩

theorem SplitAttachment.series (h : SplitAttachment J d ι) :
    PrincipalSeriesComparison J d ι := by
  intro X _ _ _ τ sm ad ir inf M central v ok one T _ _ _ δ sn adm irr fac y _ H
  obtain ⟨ρ,sat,_,loc⟩ := h v ok τ inf M sm ad ir δ sn adm irr fac
  let b : T →ₗ[K₂] K₂ := (LinearMap.proj 1).comp H.f
  have eval (g x) : b (δ g x) = H.f x g := by
    change H.f (δ g x) 1 = _
    rw [H.equiv,one_mul]
  have nz : b ≠ 0 := by
    obtain ⟨g,_,ne⟩ := H.witness
    intro z
    exact ne ((eval g y).symm.trans (by rw [z,LinearMap.zero_apply]))
  have inert := loc one central H.χ H.lc b nz
    (fun u hu x => by rw [eval]; simpa only [mul_one,b,LinearMap.comp_apply,LinearMap.proj_apply] using H.unip u hu x 1)
    (fun t x => by rw [eval]; simpa only [mul_one,b,LinearMap.comp_apply,LinearMap.proj_apply] using H.torus t x 1)
  obtain ⟨α,β,tr,wild⟩ := inert.compare.ordered.extend sat.1
  exact ⟨ρ,α,β,sat.traces,tr,wild⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
