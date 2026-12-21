import ACSP.SecondComplexFactor
import ACSP.NewvectorScalars

/-! # Newvectors and the characters of the unipotent coinvariants

The comparison concerns a complex automorphic constituent and the
usual splitting of the quaternion algebra. Neither the Hermitian form
nor a choice of its line appears in the external statement. -/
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


open ClassSet.Neighbor
set_option maxHeartbeats 4600000

def complexInertia (v : Pl) (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* ℂˣ)
    (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ (_ : Fact (below v).Prime) (e : v.adicCompletion F ≃+* ℚ_[below v]),
    Continuous e ∧ Continuous e.symm ∧
    ∃ (φ : inertia (v.adicCompletion F) →* GL (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      InertiaFormula ι ((arithmeticPrimes F).onInertia v ρ) φ N ∧
      ∀ g, (φ g).val = Matrix.diagonal
        (fun i => (χ (GLTwo.coordinate i ((unitComponent e g.val)⁻¹))).val)

def ComplexSplitAtOdd : Prop :=
  ∀ (v : Pl), (2 : 𝓞 F) ∉ v.asIdeal → ∀ s : Integral B v,
    ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent Γ₀ W),
    let π := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible π →
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
      (η : GL (Fin 2) (v.adicCompletion F) →* Y ≃ₗ[ℂ] Y),
      Smooth η → Admissible η → (∀ S, Stable η S → S ≠ ⊥ → S = ⊤) →
      IsTensorFactor (untwistedPlace J s).factor π η →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ w : Pl, w ≠ v → AwayFromTwo w → ∀ Q, NormalizedSatake P.norms π w Q →
          (arithmeticPrimes F).SphericalFormula w ι ρ Q) ∧
        (∃ a, ArtinAt v ρ a ∧ newvectorConductor η a) ∧
        (degreeOne v → (∀ u y, π (J.points.scalar u) y = y) →
          ∀ χ : (Fin 2 → (v.adicCompletion F)ˣ) →* ℂˣ, IsLocallyConstant χ →
          ∀ b : Y →ₗ[ℂ] ℂ, b ≠ 0 →
            (∀ u ∈ upperOnes (Fin 2) (v.adicCompletion F), ∀ y, b (η u y) = b y) →
            (∀ t y, b (η (diagGL t) y) = (χ t).val * b y) → complexInertia ι v χ ρ)

theorem ComplexSplitAtOdd.geometric (hd : B.definite) (law : B.NormTheorem)
    (h : ComplexSplitAtOdd J ι) : GeometricSplitAttachment J d ι := by
  intro v ok X _ _ τ inf M _ _ ir T _ _ _ δ _ _ irr fac
  obtain ⟨ad,Y,add,modY,nt,η,sm,adm,simple,tensor,u,bij,act⟩ :=
    second_factor J d ι M ir inf hd law ok.2.some δ irr fac
  obtain ⟨ρ,ct,sat,⟨a,art,new⟩,test⟩ :=
    h v ok.1 ok.2.some M.space (M.constituent inf ir) ad η sm adm simple tensor
  refine ⟨ρ,⟨ct,sat⟩,⟨a,art,(newvectorConductor.change u bij act a).mpr new⟩,?_⟩
  intro one cen χ lc b nz upper diag
  have sc (z) (y : M.space) : realizedComplex J M ir inf (J.points.scalar z) y = y := by
    obtain ⟨y,x,eq⟩ := y
    apply Subtype.ext
    change regular L.H ℂ _ y = y
    rw [← eq,← M.translate,cen]
  obtain ⟨b',nz',val⟩ := changeFunctional u bij b nz
  let e := Units.map ι.toMonoidHom
  have eq : complexInertia ι v (e.comp χ) ρ := by
    refine test one sc (e.comp χ) (lc.comp e) b' nz' ?_ ?_
    · intro g hg z
      obtain ⟨y,rfl⟩ := bij.2 z
      rw [← act,val,val,upper g hg]
    intro t z
    obtain ⟨y,rfl⟩ := bij.2 z
    rw [← act,val,val,diag,map_mul]
    rfl
  exact eq

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
