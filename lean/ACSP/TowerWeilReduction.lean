import ACSP.WeilIntegralReduction
import ACSP.HamiltonIdealTower

/-! # The actual tensor product of the integral lattice in the tower -/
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
set_option maxHeartbeats 700000
local notation "P" => FieldAt v


variable [Group.FG (Arithmetic.lattice ρ (S.level i))] (dense : DenseRange ρ)

def containsReductionAlong (T : Levels.Chain ((S.product i).K v)) (k : Type) [Field k] [CharP k 2] (dense : DenseRange ρ)
    (O : Type) [CommRing O] [Algebra O k] : Prop :=
  let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k T
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ (S.level i) (S.compact_level i) dense).1 (S.commute i v)
  ∃ j : k ⊗[O] LatticeTest O (I → P) →ₗ[k] PlaceHOne ρ (S.level i) (S.compact_level i) ((S.product i).w v) k T, Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ (S.level i)) (outside (S.level i) ((S.product i).w v))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ (χ : Multiplicative P →* Oˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
        ∀ {G : Type} [Group G] (q : G →* GroupSp I P)
          (π : G →* LatticeTest O (I → P) ≃ₗ[O] LatticeTest O (I → P)),
          IntegralAction lc q π → ∀ g b, chart g = q b → ∀ z,
            j (LinearEquiv.baseChange O k _ _ (π b) z) = a ((S.place v).chart.symm g) (j z)

set_option maxHeartbeats 2700000 in
theorem containsWeilAlong.reduction (T : Levels.Chain ((S.product i).K v))
    (h : S.containsWeilAlong i v ρ T k dense) (O : Type) [CommRing O] [IsDomain O]
    [Algebra O k] (sur : Function.Surjective (algebraMap O k)) :
    S.containsReductionAlong i v ρ T k dense O := by
  obtain ⟨j,inj,proj,all⟩ := h
  let u : k ⊗[O] LatticeTest O (I → P) ≃ₗ[k] Test k I P := residueEquiv sur
  refine ⟨j.comp u.toLinearMap,inj.comp u.injective,proj.comp u.injective,?_⟩
  intro χ lc nt
  obtain ⟨ω,cov,_,chart,eq⟩ := all (algebraMap O k) χ lc nt
  refine ⟨chart,?_⟩
  intro G _ q π lift g b e z
  have nz := reduce_ne (algebraMap O k) v.decay (v.nonzero k) lc nt
  have comm : u (LinearEquiv.baseChange O k _ _ (π b) z) = ω (chart g) (u z) := by
    obtain ⟨f,rfl⟩ := LatticeTest.pure sur z
    change residueEquiv sur ((1:k) ⊗ₜ[O] π b f) = ω (chart g) (residueEquiv sur ((1:k) ⊗ₜ[O] f))
    rw [residueEquiv_one,residueEquiv_one,e,cov.integral lc q π sur nz lift]
  exact (congrArg j comm).trans (eq g (u z))

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
