import ACSP.PrincipalHecke

/-! # The value of a compatible family of Hecke operators on a smooth vector -/
namespace ACSP.Picard.Sim.Ball.PrincipalHecke
open CosetInduction Filter Topology
noncomputable section
variable {I k Z : Type} [Field k] [CommRing Z] {t : ℕ} [Fact t.Prime]
    (P : PrincipalHecke t I k Z)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I
local notation "M" q => ((G) ⧸ K q) →₀ k
local notation "π" q => perm (K q) k

local notation "δ" => origin t I k
variable {V : Type} [AddCommGroup V] [Module k V] (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    {v : V} {q n : ℕ}

def weight (q : ℕ) (z : Z) : M q := (P.op q z).val (δ q)

theorem translate_image (z : Z) {a : G} (h : Admits n q a)
    (f : (M q) →ₗ[k] V) (hf : ∀ g x, f ((π q) g x) = ρ g (f x))
    (u : (M n) →ₗ[k] V) (hu : ∀ g x, u ((π n) g x) = ρ g (u x))
    (e : u (δ n) = ρ a (f (δ q))) :
    u (P.weight n z) = ρ a (f (P.weight q z)) := by
  have fix := translated_fixed (π q) h (origin_fixed t I k q)
  let r := evaluate (π q) fix
  have hr := evaluate_equivariant (π q) fix
  have er := origin_eval (π q) fix
  have eq : u = f.comp r := by
    apply from_origin ρ _ _ hu
    · intro g x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,show r ((π n) g x) = _ from hr g x,hf]
    · exact e.trans (by rw [LinearMap.comp_apply,show r (δ n) = _ from er,hf])
  have c := P.compatible a r hr er z
  rw [show r (δ n) = _ from er,(P.op q z).property] at c
  rw [eq,LinearMap.comp_apply,weight,c,hf]
  rfl

theorem refine_image (z : Z) (le : q ≤ n)
    (f : (M q) →ₗ[k] V) (hf : ∀ g x, f ((π q) g x) = ρ g (f x))
    (u : (M n) →ₗ[k] V) (hu : ∀ g x, u ((π n) g x) = ρ g (u x))
    (e : u (δ n) = f (δ q)) : u (P.weight n z) = f (P.weight q z) := by
  have H := P.translate_image ρ z (Admits.refine le) f hf u hu (by rw [e,map_one]; rfl)
  rw [map_one] at H
  exact H

variable [Finite I] (sm : Smooth ρ)

def value (sm : Smooth ρ) (z : Z) (x : V) : V :=
  evaluate ρ (has_level ρ sm x).choose_spec (P.weight (has_level ρ sm x).choose z)

theorem image (z : Z) (f : (M q) →ₗ[k] V)
    (hf : ∀ g x, f ((π q) g x) = ρ g (f x)) :
    P.value ρ sm z (f (δ q)) = f (P.weight q z) := by
  let x := f (δ q)
  let m := (has_level ρ sm x).choose
  have fix : ∀ g ∈ K m, ρ g x = x := (has_level ρ sm x).choose_spec
  have small : ∀ g ∈ K (max m q), ρ g x = x :=
    fun g h => fix g (full_anti (le_max_left m q) h)
  exact (P.refine_image ρ z (le_max_left m q) (evaluate ρ fix)
    (evaluate_equivariant ρ fix) _ (evaluate_equivariant ρ small)
    ((origin_eval ρ small).trans (origin_eval ρ fix).symm)).symm.trans
      (P.refine_image ρ z (le_max_right m q) f hf _ (evaluate_equivariant ρ small)
        (origin_eval ρ small))

theorem fixed_value (z : Z) (fix : ∀ g ∈ K q, ρ g v = v) :
    P.value ρ sm z v = evaluate ρ fix (P.weight q z) := by
  have h := P.image ρ sm z _ (evaluate_equivariant ρ fix)
  rwa [origin_eval] at h

theorem equivariant (z : Z) (a : G) (x : V) :
    ρ a (P.value ρ sm z x) = P.value ρ sm z (ρ a x) := by
  obtain ⟨q,fix⟩ := has_level ρ sm x
  obtain ⟨n,h⟩ := (Admits.deep q a).exists
  have fix' := translated_fixed ρ h fix
  rw [P.fixed_value ρ sm z fix,P.fixed_value ρ sm z fix']
  exact (P.translate_image ρ z h _ (evaluate_equivariant ρ fix)
    _ (evaluate_equivariant ρ fix') (by rw [origin_eval,origin_eval])).symm

end
end ACSP.Picard.Sim.Ball.PrincipalHecke
