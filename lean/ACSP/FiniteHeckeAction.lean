import ACSP.FiniteBettiCenter
import ACSP.PrincipalHecke

/-! # The action of the full Hecke algebra at a single principal level

Identify the vector x with the equivariant map sending [K] to x.
Precomposition gives a right action, so multiplication is reversed.
No compatibility between levels is needed.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "M" => ((G) ⧸ K) →₀ k
local notation "H" => hecke (K) k
local notation "δ" => origin t I k q

def orbitMap (S : PullSystem t I k B) (q : ℕ) (x : B q) : (((G) ⧸ fullLevel t I q) →₀ k) →ₗ[k] S.Limit :=
  evaluate S.rep («K» := fullLevel t I q) (v := S.inc q x) (fun _ h => S.fixed h x)

theorem orbit_origin (x : B q) : orbitMap S q x (δ) = S.inc q x :=
  origin_eval S.rep _

theorem orbit_equivariant (x : B q) (g : G) (m : M) :
    orbitMap S q x (perm (K) k g m) = S.rep g (orbitMap S q x m) :=
  evaluate_equivariant S.rep _ g m

include d in
theorem realizable (u : H) (x : B q) :
    ∃ y, S.inc q y = orbitMap S q x (u.val (δ)) := by
  apply d.fixed
  intro a ha
  rw [← orbit_equivariant,← u.property,origin_fixed t I k q a ha]

def operate (d : S.Descent) (q : ℕ) (u : hecke (fullLevel t I q) k) (x : B q) : B q :=
  (d.realizable q u x).choose

theorem apply_operate (u : H) (x : B q) :
    S.inc q (d.operate q u x) = orbitMap S q x (u.val (δ)) :=
  (d.realizable q u x).choose_spec

theorem precompose (u : H) (x : B q) :
    orbitMap S q (d.operate q u x) = (orbitMap S q x).comp u.val := by
  apply from_origin S.rep _ _ (orbit_equivariant (S := S) q _)
  · intro g m
    rw [LinearMap.comp_apply,LinearMap.comp_apply,u.property,orbit_equivariant]
  rw [orbit_origin,d.apply_operate,LinearMap.comp_apply]

include d in
theorem orbit_injective : Function.Injective (orbitMap S q) := by
  intro x y e
  exact d.inj q ((orbit_origin (S := S) q x).symm.trans
    ((DFunLike.congr_fun e (δ)).trans (orbit_origin (S := S) q y)))

theorem orbit_add (x y : B q) :
    orbitMap S q (x+y) = orbitMap S q x + orbitMap S q y := by
  apply from_origin S.rep _ _ (orbit_equivariant (S := S) q _)
  · intro g m
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,orbit_equivariant,orbit_equivariant]
  rw [LinearMap.add_apply,orbit_origin,orbit_origin,orbit_origin,map_add]

theorem orbit_smul (a : k) (x : B q) :
    orbitMap S q (a • x) = a • orbitMap S q x := by
  apply from_origin S.rep _ _ (orbit_equivariant (S := S) q _)
  · intro g m
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,orbit_equivariant]
  rw [LinearMap.smul_apply,orbit_origin,orbit_origin,map_smul]

def heckeOp (d : S.Descent) (q : ℕ) (u : hecke (fullLevel t I q) k) : Module.End k (B q) where
  toFun := d.operate q u
  map_add' x y := by
    apply d.orbit_injective q
    rw [d.precompose,orbit_add,orbit_add,d.precompose,d.precompose,LinearMap.add_comp]
  map_smul' a x := by
    apply d.orbit_injective q
    rw [d.precompose,orbit_smul,RingHom.id_apply,orbit_smul,d.precompose]
    rfl

theorem reversed (u v : H) :
    d.heckeOp q (u*v) = d.heckeOp q v * d.heckeOp q u := by
  apply LinearMap.ext
  intro x
  apply d.orbit_injective q
  change orbitMap S q (d.operate q (u*v) x) = orbitMap S q (d.operate q v (d.operate q u x))
  rw [d.precompose,d.precompose,d.precompose]
  rfl

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
