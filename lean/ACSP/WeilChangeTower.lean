import ACSP.HamiltonConclusion

/-! # The Weil embedding for every decreasing sequence of open levels
with trivial intersection at the chosen place

Both direct limits identify with the same space of characters.
Transport the embedding through this space, so its restriction to
the congruence kernel and the action by conjugation are unchanged. -/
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


variable [Group.FG (Arithmetic.lattice ρ (S.level i))] (dense : DenseRange ρ)

def containsWeilAlong (T : Levels.Chain ((S.product i).K v)) (k : Type) [Field k] [CharP k 2] (dense : DenseRange ρ) : Prop :=
  let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k T
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let a := placeAction (ι := (S.place v).factor.incl) e
    (properties ρ (S.level i) (S.compact_level i) dense).1 (S.commute i v)
  ∃ j : Test k I P →ₗ[k] PlaceHOne ρ (S.level i) (S.compact_level i) ((S.product i).w v) k T, Function.Injective j ∧
    Function.Injective ((OddTower.project (p ρ (S.level i)) (outside (S.level i) ((S.product i).w v))).comp
      (e.toLinearMap.comp j)) ∧
    ∀ {C : Type} [CommRing C] [IsDomain C] (σ : C →+* k) (χ : Multiplicative P →* Cˣ)
      (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x))), (∃ x, χ (.ofAdd x) ≠ 1) →
      ∃ ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P, Covariant (reduce_lc σ lc) ω ∧
        (∀ f, IsLocallyConstant (fun g => ω g f)) ∧
        ∃ chart : (L).G v.val ≃ₜ* GroupSp I P,
          ∀ g z, j (ω (chart g) z) = a ((S.place v).chart.symm g) (j z)


set_option maxHeartbeats 2200000 in
theorem change_tower (T : Levels.Chain ((S.product i).K v))
    (h : S.containsWeil i v ρ k dense) : S.containsWeilAlong i v ρ T k dense := by
  let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k (S.tower i v).levels
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  let u := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k T
    dense ((S.product i).continuous_w v (S.place v).pr) ((S.product i).onto_w v)
  obtain ⟨j,inj,proj,all⟩ := h
  let l := u.symm.toLinearMap.comp (e.toLinearMap.comp j)
  refine ⟨l,u.symm.injective.comp (e.injective.comp inj),?_,?_⟩
  · have eq : u.toLinearMap.comp l = e.toLinearMap.comp j := by
      apply LinearMap.ext
      intro z
      exact u.apply_symm_apply (e (j z))
    change Function.Injective ((OddTower.project (p ρ (S.level i))
      (outside (S.level i) ((S.product i).w v))).comp (u.toLinearMap.comp l))
    rw [eq]
    exact proj
  intro C _ _ σ χ lc nt
  obtain ⟨ω,cov,sm,chart,act⟩ := all σ χ lc nt
  refine ⟨ω,cov,sm,chart,?_⟩
  intro g z
  let y := (S.place v).chart.symm g
  let op := OddTower.act k (properties ρ (S.level i) (S.compact_level i) dense).1
    (S.commute i v) ((S.place v).factor.incl.rangeRestrict y)
  change u.symm (e (j (ω (chart g) z))) = u.symm (op (u (u.symm (e (j z)))))
  rw [act,u.apply_symm_apply]
  change u.symm (e (e.symm (op (e (j z))))) = _
  rw [e.apply_symm_apply]

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
