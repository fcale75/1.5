import ACSP.HeckeReconstruction

/-! # Compatible Hecke operators give an element of the smooth center -/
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
variable [Finite I] (sm : Smooth ρ)

def linear (sm : Smooth ρ) (z : Z) : Module.End k V where
  toFun := P.value ρ sm z
  map_add' := by
    intro x y
    obtain ⟨m,hx⟩ := has_level ρ sm x
    obtain ⟨l,hy⟩ := has_level ρ sm y
    let q := max m l
    have a : ∀ g ∈ K q, ρ g x = x := fun g h => hx g (full_anti (le_max_left m l) h)
    have b : ∀ g ∈ K q, ρ g y = y := fun g h => hy g (full_anti (le_max_right m l) h)
    have eq := P.image ρ sm z (evaluate ρ a + evaluate ρ b) (by
      intro g u
      rw [LinearMap.add_apply,LinearMap.add_apply,map_add,
        evaluate_equivariant,evaluate_equivariant])
    rw [LinearMap.add_apply,origin_eval,origin_eval,LinearMap.add_apply] at eq
    rw [P.fixed_value ρ sm z a,P.fixed_value ρ sm z b,eq]
  map_smul' := by
    intro c x
    obtain ⟨q,hx⟩ := has_level ρ sm x
    have eq := P.image ρ sm z (c • evaluate ρ hx) (by
      intro g u
      rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,evaluate_equivariant])
    rw [LinearMap.smul_apply,origin_eval,LinearMap.smul_apply] at eq
    rw [P.fixed_value ρ sm z hx,eq]
    rfl

def action (sm : Smooth ρ) : Z →+* Module.End k V where
  toFun := P.linear ρ sm
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨q,hx⟩ := has_level ρ sm x
    change P.value ρ sm 1 x = x
    rw [P.fixed_value ρ sm 1 hx,weight,map_one]
    exact origin_eval ρ hx
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨q,hx⟩ := has_level ρ sm x
    change P.value ρ sm 0 x = 0
    rw [P.fixed_value ρ sm 0 hx,weight,map_zero]
    exact map_zero _
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro x
    obtain ⟨q,hx⟩ := has_level ρ sm x
    change P.value ρ sm (z+w) x = P.value ρ sm z x + P.value ρ sm w x
    rw [P.fixed_value ρ sm _ hx,P.fixed_value ρ sm z hx,P.fixed_value ρ sm w hx,
      weight,map_add]
    exact map_add _ _ _
  map_mul' := by
    intro z w
    apply LinearMap.ext
    intro x
    obtain ⟨q,hx⟩ := has_level ρ sm x
    change P.value ρ sm (z*w) x = P.value ρ sm z (P.value ρ sm w x)
    have eq := P.image ρ sm z ((evaluate ρ hx).comp (P.op q w).val) (by
      intro g u
      rw [LinearMap.comp_apply,LinearMap.comp_apply,(P.op q w).property,evaluate_equivariant])
    rw [P.fixed_value ρ sm w hx,P.fixed_value ρ sm (z*w) hx,mul_comm,weight,map_mul]
    exact eq.symm

def center : SmoothCenter (G) k Z where
  act σ smooth := P.action σ smooth
  commutes σ smooth := P.equivariant σ smooth
  natural := by
    intro X Y _ _ _ _ σ τ hs ht f hf z x
    obtain ⟨q,hx⟩ := has_level σ hs x
    have eq := P.image τ ht z (f.comp (evaluate σ hx)) (by
      intro g u
      rw [LinearMap.comp_apply,LinearMap.comp_apply,evaluate_equivariant,hf])
    rw [LinearMap.comp_apply,origin_eval] at eq
    change f (P.value σ hs z x) = P.value τ ht z (f x)
    rw [P.fixed_value σ hs z hx,eq]
    rfl

theorem recovers (q : ℕ) (z : Z) :
    coefficients (K q) P.center (full_open q) z = P.weight q z :=
  P.image (π q) (smooth (K q) (full_open q)) z LinearMap.id (fun _ _ => rfl)

theorem recovers_op (q : ℕ) (z : Z) :
    specialize (K q) P.center (full_open q) z = P.op q z := by
  apply Subtype.ext
  exact from_origin (π q) _ _ (specialize (K q) P.center (full_open q) z).property
    (P.op q z).property (P.recovers q z)

end
end ACSP.Picard.Sim.Ball.PrincipalHecke
