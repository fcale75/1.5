import ACSP.HeckeCenterAction
import ACSP.LabelMaps

/-! # Recovering an action from the principal Hecke algebras

It suffices to check compatibility for the maps of permutation
modules taking the identity coset to a single translated coset.
Such a map exists at every sufficiently deep source level.
-/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter Topology
noncomputable section
section
variable (t : ℕ) [Fact t.Prime] (I k : Type) [Field k] (Z : Type) [CommRing Z]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I
local notation "M" q => ((G) ⧸ K q) →₀ k
local notation "π" q => perm (K q) k

def origin (q : ℕ) : M q :=
  Finsupp.single (QuotientGroup.mk 1) 1

local notation "δ" => origin t I k

theorem origin_fixed (q : ℕ) (a : G) (h : a ∈ K q) :
    (π q) a (δ q) = δ q := by
  rw [origin,basis]
  have e : a • (QuotientGroup.mk (1:G) : G ⧸ K q) = QuotientGroup.mk (1:G) := by
    change (QuotientGroup.mk (a*1) : G ⧸ K q) = _
    rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
    exact h
  rw [e]

structure PrincipalHecke where
  op : ∀ q, Z →+* hecke (K q) k
  compatible : ∀ {n q : ℕ} (a : G) (f : (M n) →ₗ[k] (M q)),
    (∀ g x, f ((π n) g x) = (π q) g (f x)) → f (δ n) = (π q) a (δ q) →
      ∀ z, f ((op n z).val (δ n)) = (op q z).val (f (δ n))

end
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I
local notation "M" q => ((G) ⧸ K q) →₀ k
local notation "π" q => perm (K q) k

local notation "δ" => origin t I k
variable {V : Type} [AddCommGroup V] [Module k V] (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    {v : V} {q n : ℕ}

theorem origin_eval (fix : ∀ a ∈ K q, ρ a v = v) :
    evaluate ρ fix (δ q) = v := by
  rw [origin,evaluate_point,map_one,one_smul]
  rfl

theorem from_origin (f h : (M q) →ₗ[k] V)
    (hf : ∀ g x, f ((π q) g x) = ρ g (f x))
    (hh : ∀ g x, h ((π q) g x) = ρ g (h x))
    (e : f (δ q) = h (δ q)) : f = h := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single i c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
    have eq : Finsupp.single (QuotientGroup.mk g) c = c • (π q) g (δ q) := by
      rw [origin,basis,Finsupp.smul_single,smul_eq_mul,mul_one]
      change _ = Finsupp.single (QuotientGroup.mk (g*1)) c
      rw [mul_one]
    rw [eq,map_smul,map_smul,hf,hh,e]

theorem translated_fixed {a : G} (h : Admits n q a) (fix : ∀ g ∈ K q, ρ g v = v) :
    ∀ g ∈ K n, ρ g (ρ a v) = ρ a v := by
  intro g hg
  have e := fix _ (h g hg)
  calc
    ρ g (ρ a v) = ρ a (ρ (a⁻¹ * g * a) v) := by
      rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
        ← mul_assoc,mul_inv_cancel_left]
    _ = ρ a v := congrArg (ρ a) e

theorem has_level [Finite I] (sm : Smooth ρ) (x : V) :
    ∃ q, ∀ g ∈ K q, ρ g x = x := by
  have h : {g : G | ρ g x = x} ∈ 𝓝 1 := by
    filter_upwards [(sm x).eventually_eq 1] with g hg
    exact hg.trans (by rw [map_one]; rfl)
  obtain ⟨q,hq⟩ := (deep_small h).exists
  exact ⟨q,fun g hg => hq g (mem_full.mp hg)⟩

end
end ACSP.Picard.Sim.Ball
