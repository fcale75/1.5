import ACSP.WeilClassicalAtPlace

/-! # One injection for the two descriptions of the Weil representation

The level W is any open subgroup inside the original level. For each
odd place the same map on reduced test functions works simultaneously
for all characters and all characteristic-zero actions lifting them. -/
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
set_option maxHeartbeats 900000
local notation "P" => FieldAt v



open RestrictedPlace
variable {W : OpenSubgroup (FiniteIsometries.groups B d).H}
    (le : W ≤ S.level i) (cw : IsCompact (W : Set (FiniteIsometries.groups B d).H))

variable [Group.FG (Arithmetic.lattice ρ W)] (dense : DenseRange ρ)
variable {C : Type} [CommRing C] [IsDomain C]
    (σ : C →+* k)
    (lift : ∀ (χ : Multiplicative (FieldAt v) →* Cˣ),
      IsLocallyConstant (fun x : FieldAt v => χ (.ofAdd x)) →
      (GroupSp I (FieldAt v) →* Test k I (FieldAt v) ≃ₗ[k] Test k I (FieldAt v)) → Prop)
def containsBothAt (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H))
    (dense : DenseRange ρ) : Prop :=
  let e := place_tower ρ W cw (toImage ((S.product i).w v) le) k (RestrictedPlace.chain ((S.product i).w v) le ((S.idealTower i v).levels))
    dense (RestrictedPlace.continuous ((S.product i).w v) le ((S.product i).continuous_w v (S.place v).pr))
      (RestrictedPlace.onto ((S.product i).w v) le)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ W cw dense).1 (RestrictedPlace.commute ((S.product i).w v) le (S.commute i v))
  ∃ j : Test k I P →ₗ[k] PlaceHOne ρ W cw (toImage ((S.product i).w v) le) k (RestrictedPlace.chain ((S.product i).w v) le ((S.idealTower i v).levels)),
    Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ W) (outside W (toImage ((S.product i).w v) le))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ (χ : Multiplicative P →* Cˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P,
        Covariant (reduce_lc σ lc) ω ∧
        (∀ f, IsLocallyConstant (fun g => ω g f)) ∧
        ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
          (∀ g z, j (ω (chart g) z) = a ((S.place v).chart.symm g) (j z)) ∧
          lift χ lc ω

theorem containsAt.both
    (good : ∀ χ lc, (∃ x, χ (.ofAdd x) ≠ 1) → ∀ ω,
      Covariant (reduce_lc σ lc) ω → lift χ lc ω) (h : S.containsAt i v ρ le cw k dense) :
    S.containsBothAt i v ρ σ lift le cw dense :=
  Exists.imp (fun _ hj => ⟨hj.1,hj.2.1,fun χ lc nt =>
    Exists.imp (fun ω hw => ⟨hw.1,hw.2.1,Exists.imp (fun _ he =>
      ⟨he,good χ lc nt ω hw.1⟩) hw.2.2⟩) (hj.2.2 σ χ lc nt)⟩) h

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
