import ACSP.HamiltonProduct
import ACSP.OccurrenceCoordinates

/-!
# An embedding with the action of the original local group

Use the same linear injection for every additive character. The only
change is the identification of the symplectic group with the local
isometry group.
-/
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

open Kernel OddTower
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    (S : Choices B d) (i : I) (v : OddPlace F) (ρ : R →* (FiniteIsometries.groups B d).H)

namespace Choices
set_option maxHeartbeats 700000
local notation "P" => FieldAt v

abbrev towerHOne (k : Type) [Field k] :=
  PlaceHOne ρ (S.level i) (S.compact_level i) ((S.product i).w v) k (S.tower i v).levels

theorem congruence_at (g : Arithmetic.lattice ρ (S.level i)) (n : ℕ) :
    g ∈ Levels.GroupAt (Levels.inclusion (Arithmetic.lattice ρ (S.level i)))
      (atPlace ρ (S.level i) (S.compact_level i) ((S.product i).w v))
      (OrderDual.toDual ((S.tower i v).levels.U n)) ↔
    ∀ a b, ‖((S.place v).factor.proj (ρ g.val)).val a b -
      (1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt v)) a b‖ ≤ ‖(v.p : FieldAt v)‖^n :=
  (S.tower i v).member _ _ g n

variable [Group.FG (Arithmetic.lattice ρ (S.level i))] (dense : DenseRange ρ)

def containsWeil (k : Type) [Field k] [CharP k 2] (dense : DenseRange ρ) : Prop :=
  let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k (S.tower i v).levels
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ (S.level i) (S.compact_level i) dense).1 (S.commute i v)
  ∃ j : Test k I P →ₗ[k] S.towerHOne i v ρ k, Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ (S.level i)) (outside (S.level i) ((S.product i).w v))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ {C : Type} [CommRing C] [IsDomain C] (σ : C →+* k) (χ : Multiplicative P →* Cˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P, Covariant (reduce_lc σ lc) ω ∧
        (∀ f, IsLocallyConstant (fun g => ω g f)) ∧
        ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
          ∀ g z, j (ω (chart g) z) = a ((S.place v).chart.symm g) (j z)

set_option maxHeartbeats 2100000 in
theorem contains_of_occurs
    (h : Occurs (ι := (S.place v).factor.incl) (S.tower i v).levels (S.compact_level i) dense
      ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v) (S.commute i v) k) :
    S.containsWeil i v ρ k dense := by
  obtain ⟨⟨j,inj,proj,all⟩,_⟩ := h
  refine ⟨j,inj,proj,?_⟩
  intro C _ _ σ χ lc nt
  obtain ⟨ω,⟨cov,sm⟩,_⟩ := weil_at_odd_place i v σ χ lc nt
  obtain ⟨c,hc⟩ := all σ χ lc nt ω cov
  let change' : GroupSp I P ≃ₜ* GroupSp I P :=
    { toMulEquiv := change c
      continuous_toFun := continuous_change c
      continuous_invFun := continuous_change c⁻¹ }
  refine ⟨ω,cov,sm,(S.place v).chart.symm.trans change'.symm,?_⟩
  intro g z
  have eq := hc (change'.symm ((S.place v).chart.symm g)) z
  rw [show change c (change'.symm ((S.place v).chart.symm g)) = _ from
    change'.apply_symm_apply ((S.place v).chart.symm g)] at eq
  exact eq

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
