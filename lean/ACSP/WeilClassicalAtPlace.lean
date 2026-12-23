import ACSP.TowerClassicalWeil

/-! # Identifying the classical reduction for a fixed character -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Kernel OddTower Weil Weil.LatticeTest
open scoped TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    (S : Choices B d) (i : I) (v : OddPlace F) (ρ : R →* (FiniteIsometries.groups B d).H)

namespace Choices
set_option maxHeartbeats 1800000
local notation "P" => FieldAt v




open IsLocalRing
local notation "E₂" => PadicAlgCl 2
local notation "O" => Hecke.integers (E₂)
local notation "k₂" => ResidueField (O)
attribute [local instance] TheoremA.residualTwo TheoremA.residualClosed TheoremA.residualAlgebra



def classicalLift (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x)))
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P) : Prop :=
        ∀ {G : Type} [Group G] (q : G →* GroupSp I P)
          (π : G →* Test (E₂) I P ≃ₗ[E₂] Test (E₂) I P),
          SignedAction lc q π →
          ∃ σ : G →* LatticeTest (O) (I → P) ≃ₗ[O] LatticeTest (O) (I → P),
            IntegralAction lc q σ ∧
            (∀ b f, residueMap (O) (E₂) _ (σ b f) = π b (residueMap (O) (E₂) _ f)) ∧
            ∀ b f, ω (q b) (residueMap (O) k₂ _ f) =
              residueMap (O) k₂ _ (σ b f)

theorem reduce_classical (χ : Multiplicative P →* (O)ˣ)
    (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))) (nt : ∃ x, χ (.ofAdd x) ≠ 1)
    (ω : GroupSp I P →* Test k₂ I P ≃ₗ[k₂] Test k₂ I P)
    (cov : Covariant (reduce_lc (algebraMap (O) k₂) lc) ω) :
    classicalLift v χ lc ω := by
  intro G _ q π signed
  have nz := reduce_ne (algebraMap (O) k₂) v.decay (v.nonzero k₂) lc nt
  obtain ⟨σ,act,e⟩ := signed.integral lc q π nz
  exact ⟨σ,act,e,cov.integral lc q σ residue_surjective nz act⟩

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
