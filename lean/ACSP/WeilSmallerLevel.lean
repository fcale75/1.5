import ACSP.RestrictionOnPlaceCohomology
import ACSP.HamiltonIdealTower

/-! # The full Weil representation after shrinking the initial level

Fix W inside the original level. At v the levels are obtained by imposing
the same matrix congruences on elements of W. No product decomposition
of W, or surjectivity onto the original local compact, is required. -/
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


open RestrictedPlace IsLocalRing
variable {W : OpenSubgroup (FiniteIsometries.groups B d).H}
    (le : W ≤ S.level i) (cw : IsCompact (W : Set (FiniteIsometries.groups B d).H))
local notation "O" => v.val.adicCompletionIntegers F

theorem smaller_congruence (g : Arithmetic.lattice ρ W) (n : ℕ) :
    g ∈ Levels.GroupAt (Levels.inclusion (Arithmetic.lattice ρ W))
      (atPlace ρ W cw (toImage ((S.product i).w v) le))
      (OrderDual.toDual ((RestrictedPlace.chain ((S.product i).w v) le ((S.idealTower i v).levels)).U n)) ↔
    ∀ a b, ∃ y : O, y ∈ maximalIdeal (O)^n ∧
      ((S.place v).factor.proj (ρ g.val)).val a b -
        (1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt v)) a b = y.val := by
  rw [RestrictedPlace.member ((S.product i).w v) le ρ (S.compact_level i) cw ((S.idealTower i v).levels) n g]
  exact S.ideal_congruence i v ρ _ n

variable [Group.FG (Arithmetic.lattice ρ W)] (dense : DenseRange ρ)

def containsAt (le : W ≤ S.level i) (cw : IsCompact (W : Set (L).H))
    (k : Type) [Field k] [CharP k 2] (dense : DenseRange ρ) : Prop :=
  let e := place_tower ρ W cw (toImage ((S.product i).w v) le) k (RestrictedPlace.chain ((S.product i).w v) le ((S.idealTower i v).levels))
    dense (RestrictedPlace.continuous ((S.product i).w v) le ((S.product i).continuous_w v (S.place v).pr))
      (RestrictedPlace.onto ((S.product i).w v) le)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ W cw dense).1 (RestrictedPlace.commute ((S.product i).w v) le (S.commute i v))
  ∃ j : Test k I P →ₗ[k] PlaceHOne ρ W cw (toImage ((S.product i).w v) le) k (RestrictedPlace.chain ((S.product i).w v) le ((S.idealTower i v).levels)),
    Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ W) (outside W (toImage ((S.product i).w v) le))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ {C : Type} [CommRing C] [IsDomain C] (σ : C →+* k) (χ : Multiplicative P →* Cˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P, Covariant (reduce_lc σ lc) ω ∧
        (∀ f, IsLocallyConstant (fun g => ω g f)) ∧
        ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
          ∀ g z, j (ω (chart g) z) = a ((S.place v).chart.symm g) (j z)

set_option maxHeartbeats 5000000 in
theorem contains_at_smaller [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (h : S.containsWeilAlong i v ρ ((S.idealTower i v).levels) k dense) :
    S.containsAt i v ρ le cw k dense := by
  obtain ⟨j,_,det,all⟩ := h
  obtain ⟨l,inj,detected,act⟩ := RestrictedPlace.transfer
    (X := Test k I P) (w := (S.product i).w v) (k := k) (ρ := ρ)
    (ι := (S.place v).factor.incl) le (S.compact_level i) cw dense
    ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v) ((S.idealTower i v).levels) j det (S.commute i v)
  refine ⟨l,inj,detected,?_⟩
  intro C _ _ σ χ lc nt
  obtain ⟨ω,cov,sm,chart,eq⟩ := all σ χ lc nt
  exact ⟨ω,cov,sm,chart,fun g z => act ((S.place v).chart.symm g) (ω (chart g) z) z (eq g z)⟩

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
