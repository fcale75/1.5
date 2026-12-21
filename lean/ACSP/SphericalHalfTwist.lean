import ACSP.SphericalAlgebraRoots
import ACSP.DivisionInertialTypes

/-! # The half twist at geometric Frobenius in parallel weight two -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
open LocalGroups Hecke HeightOneSpectrum
namespace FiniteIsometries
open SplitReduction
set_option maxHeartbeats 2400000

open Weil FiniteIdeles
variable (J : LocalAlgebras B P)

variable {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)

open LocalInertia FrobeniusPlaces QuadraticForms
local notation "K₂" => PadicAlgCl 2
variable (e : K₂ ≃+* ℂ) (ρ : Galois F →* GL (Fin 2) K₂)

/-- At a split unramified place the untwisted parameter has the two
inducing values as eigenvalues. The twist by |det|^(-1/2) multiplies
geometric Frobenius by the positive square root of the residue cardinality. -/
def sphericalWD (v : Pl) : Prop :=
  ∀ (s : ℂˣ) (a b : ℂ), sphericalRoots J σ v s a b →
    InertiaFormula e ((arithmeticPrimes F).onInertia v ρ) 1 0 ∧
    ∃ (g : Galois (v.adicCompletion F)) (m : GL (Fin 2) ℂ),
      geometricLift v g ∧ m.val.trace = a+b ∧ m.val.det = a*b ∧
      FrobeniusFormula e (ρ ((arithmeticPrimes F).decomposition v g))
        (GeneralLinearGroup.scalar (Fin 2) s * m)

open Polynomial

theorem twisted_polynomial (s : ℂˣ) (m : GL (Fin 2) ℂ) (a b : ℂ)
    (tr : m.val.trace = a+b) (det : m.val.det = a*b) :
    (GeneralLinearGroup.scalar (Fin 2) s * m).val.charpoly =
      (Polynomial.X - C (s.val*a)) * (Polynomial.X - C (s.val*b)) := by
  have eq : (GeneralLinearGroup.scalar (Fin 2) s * m).val = s.val • m.val := by
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,Matrix.one_mul]
  rw [eq,charpoly_fin_two,trace_smul,smul_eq_mul,det_smul,Fintype.card_fin,tr,det]
  simp only [map_add,map_mul,map_pow]
  ring

variable {J σ e ρ}
theorem sphericalWD.formula (h : sphericalWD J σ e ρ v)
    (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (odd : AwayFromTwo v) {q : Polynomial ℂ} (sat : NormalizedSatake P.norms σ v q) :
    (arithmeticPrimes F).SphericalFormula v e ρ q := by
  obtain ⟨s,a,b,roots,rfl⟩ := spherical_polynomial J sm ad irr odd sat
  obtain ⟨unr,g,m,lift,tr,det,comp⟩ := h s a b roots
  exact ⟨unr,g,_,lift,comp,twisted_polynomial s m a b tr det⟩

end FiniteIsometries
end
end ACSP.Arithmetic
