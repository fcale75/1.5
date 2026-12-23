import ACSP.WeilIntegralRestriction
import ACSP.TheoremAWeilReduction

/-! # Reduction in the tower starting with an action on characteristic-zero test functions -/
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
set_option maxHeartbeats 3900000
local notation "P" => FieldAt v


variable [Group.FG (Arithmetic.lattice ρ (S.level i))] (dense : DenseRange ρ)

open IsLocalRing
local notation "E₂" => PadicAlgCl 2
local notation "O" => Hecke.integers (E₂)
local notation "k₂" => ResidueField (O)
attribute [local instance] TheoremA.residualTwo TheoremA.residualClosed TheoremA.residualAlgebra

def containsClassicalAlong (T : Levels.Chain ((S.product i).K v)) (dense : DenseRange ρ) : Prop :=
  let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k₂ T
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ (S.level i) (S.compact_level i) dense).1 (S.commute i v)
  ∃ j : k₂ ⊗[O] LatticeTest O (I → P) →ₗ[k₂] PlaceHOne ρ (S.level i) (S.compact_level i) ((S.product i).w v) k₂ T, Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ (S.level i)) (outside (S.level i) ((S.product i).w v))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ (χ : Multiplicative P →* (O)ˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
        ∀ {G : Type} [Group G] (q : G →* GroupSp I P)
          (π : G →* Test (E₂) I P ≃ₗ[E₂] Test (E₂) I P),
          SignedAction lc q π →
          ∃ σ : G →* LatticeTest (O) (I → P) ≃ₗ[O] LatticeTest (O) (I → P),
            IntegralAction lc q σ ∧
            (∀ b f, residueMap (O) (E₂) _ (σ b f) = π b (residueMap (O) (E₂) _ f)) ∧
            ∀ g b, chart g = q b → ∀ z,
              j (LinearEquiv.baseChange (O) k₂ _ _ (σ b) z) = a ((S.place v).chart.symm g) (j z)

theorem containsReductionAlong.classical (T : Levels.Chain ((S.product i).K v))
    (h : S.containsReductionAlong i v ρ T k₂ dense (O)) :
    S.containsClassicalAlong i v ρ T dense := by
  obtain ⟨j,inj,proj,all⟩ := h
  refine ⟨j,inj,proj,?_⟩
  intro χ lc nt
  obtain ⟨chart,e⟩ := all χ lc nt
  refine ⟨chart,?_⟩
  intro G _ q π signed
  have nz := reduce_ne (residue (O)) v.decay (v.nonzero k₂) lc nt
  obtain ⟨σ,act,eq⟩ := signed.integral lc q π nz
  exact ⟨σ,act,eq,e q σ act⟩

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
