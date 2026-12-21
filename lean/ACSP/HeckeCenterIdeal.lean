import ACSP.WildBettiLocalization

/-! # The ideal of the centre of the Hecke algebra killing one fixed vector

An operator kills a fixed vector precisely when precomposition kills
its entire equivariant map from the permutation module. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction
noncomputable section
variable {I k Z : Type} [Field k] {t : ℕ} [Fact t.Prime] [CommRing Z]
    (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "H" => hecke (K) k
local notation "R" => Subring.center (H)
local notation "δ" => origin t I k q
variable {V : Type} [AddCommGroup V] [Module k V]
    (σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) {y : V}
    (fix : ∀ g ∈ fullLevel t I q, σ g y = y)

def vectorIdeal : Ideal (R) where
  carrier := {u | ∀ x, evaluate σ fix (u.val.val x) = 0}
  zero_mem' := by
    intro x
    exact map_zero _
  add_mem' := by
    intro u v hu hv x
    change evaluate σ fix (u.val.val x + v.val.val x) = 0
    rw [map_add,hu,hv,add_zero]
  smul_mem' := by
    intro u v hv
    rw [smul_eq_mul,mul_comm]
    exact fun x => hv (u.val.val x)

theorem mem_vectorIdeal (u : R) :
    u ∈ vectorIdeal q σ fix ↔ evaluate σ fix (u.val.val (δ)) = 0 := by
  refine ⟨fun h => h _,fun h => ?_⟩
  have eq : (evaluate σ fix).comp u.val.val = 0 := by
    apply from_origin σ
    · intro g x
      rw [LinearMap.comp_apply,u.val.property,evaluate_equivariant]
      rfl
    · intro g x
      rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
    exact h
  exact fun x => DFunLike.congr_fun eq x

theorem vectorIdeal_proper (ny : y ≠ 0) : vectorIdeal q σ fix ≠ ⊤ := by
  intro bad
  have h := (mem_vectorIdeal q σ fix 1).mp (by rw [bad]; trivial)
  exact ny ((origin_eval σ fix).symm.trans h)

variable [Fintype I] (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)

def heckeCenterMap : Z →+* Subring.center (hecke (fullLevel t I q) k) :=
  (specialize (K) C (full_open q)).codRestrict (Subring.center (H))
    (fun z => Subring.mem_center_iff.mpr (fun u => (hecke_central (K) (full_open q) C z u).symm))

theorem mem_centerMap (sm : Smooth σ) (z : Z) :
    heckeCenterMap q C z ∈ vectorIdeal q σ fix ↔ C.act σ sm z y = 0 := by
  rw [mem_vectorIdeal,fixed_action (K) (full_open q) C σ sm z fix]
  rfl

end
end ACSP.Picard.Sim.Ball
