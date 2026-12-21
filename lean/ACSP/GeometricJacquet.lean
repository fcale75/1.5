import ACSP.SplitJacquetInertia
import ACSP.GeometricWeilFrobenius

/-! # Inertia in a principal series at an auxiliary split prime

Geometric reciprocity on units uses the cyclotomic character. The
arithmetic parameter is the dual and hence uses its inverse. -/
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

def GeometricJacquet (v : Pl) (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ)
    (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ (_ : Fact (below v).Prime) (e : v.adicCompletion F ≃+* ℚ_[below v]),
    Continuous e ∧ Continuous e.symm ∧
    ∃ (φ : inertia (v.adicCompletion F) →* GL (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      InertiaFormula ι ((arithmeticPrimes F).onInertia v ρ) φ N ∧
      ∀ g, (φ g).val = Matrix.diagonal
        (fun i => ι (χ (GLTwo.coordinate i ((unitComponent e g.val)⁻¹))).val)

theorem GeometricJacquet.arithmetic {v : Pl}
    {χ : (Fin 2 → (v.adicCompletion F)ˣ) →* K₂ˣ}
    (h : GeometricJacquet ι v χ π) : InertialValues v χ (dualTwo.comp π) := by
  obtain ⟨p,e,ct,cs,φ,N,eq,diag⟩ := h
  refine ⟨p,e,ct,cs,?_⟩
  intro g hg
  let y : inertia (v.adicCompletion F) := ⟨g,hg⟩
  have m := eq.trace y⁻¹
  rw [diag,trace_fin_two,diagonal_apply_eq,diagonal_apply_eq,Subgroup.coe_inv,
    map_inv (unitComponent e),inv_inv,← map_add] at m
  apply ι.injective
  rw [MonoidHom.comp_apply,dualTwo_trace,← map_inv ((Rec).decomposition v)]
  exact m.symm

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
