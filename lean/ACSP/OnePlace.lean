import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# A single local factor suffices for Theorem A

Use one auxiliary place where a vector has been detected in the odd tower.
At the desired place we only need the local inclusion from Lemma 3.3.
The stronger assertion about a restricted tensor product is not a hypothesis.
-/
namespace ACSP.OnePlace

variable {k : Type*} [Field k] {G : Type*} [Group G]
  {W V : Type*} [AddCommGroup W] [Module k W] [DistribMulAction G W]
  [AddCommGroup V] [Module k V] [DistribMulAction G V]

/-- The part of the local structure theorem needed on a single copy W.
Here φ is the integral ball. S is the even functions vanishing at zero. -/
structure Ball (G : Type*) [Group G] [DistribMulAction G W]
    (φ : W) (S : Submodule k W) : Prop where
  contained : ∀ U : Submodule k W, U ≠ ⊥ →
    (∀ (g : G) (x : W), x ∈ U → g • x ∈ U) → S ≤ U
  diff : ∀ g : G, g • φ - φ ∈ S

/-- At the auxiliary place, if Tφ is fixed, T vanishes on S. -/
theorem killed_of_fixed {φ : W} {S : Submodule k W} (B : Ball G φ S)
    (moved : ∃ g : G, g • φ ≠ φ)
    (T : W →ₗ[k] V) (eqv : ∀ (g : G) x, T (g • x) = g • T x)
    (fixed : ∀ g : G, g • T φ = T φ) : S ≤ T.ker := by
  apply B.contained
  · obtain ⟨g,hg⟩ := moved
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨g • φ - φ, LinearMap.mem_ker.mpr ?_, sub_ne_zero.mpr hg⟩
    rw [map_sub, eqv, fixed, sub_self]
  · intro g x hx
    rw [LinearMap.mem_ker, eqv, LinearMap.mem_ker.mp hx, smul_zero]

/-- P is passage from the odd tower to the full tower modulo invariants.
Its kernel is fixed under the auxiliary group. A witness in S forces
the common ball to remain nonzero in the target. -/
theorem ball_survives {L : Type*} [AddCommGroup L] [Module k L]
    {φ : W} {S : Submodule k W} (B : Ball G φ S)
    (moved : ∃ g : G, g • φ ≠ φ)
    (T : W →ₗ[k] V) (eqv : ∀ (g : G) x, T (g • x) = g • T x)
    (P : V →ₗ[k] L) (fixedKer : ∀ y, P y = 0 → ∀ g : G, g • y = y)
    (b : W) (hb : b ∈ S) (detect : T b ≠ 0) : P (T φ) ≠ 0 := by
  intro vanished
  exact detect (killed_of_fixed B moved T eqv (fixedKer _ vanished) hb)

/-- At any desired place, a nonzero image of the common ball now
forces injectivity on all of W, including functions which are not even. -/
theorem injective {φ : W} {S : Submodule k W} (B : Ball G φ S)
    (T : W →ₗ[k] V) (eqv : ∀ (g : G) x, T (g • x) = g • T x)
    (noFixed : ∀ y : V, (∀ g : G, g • y = y) → y = 0)
    (nonzero : T φ ≠ 0) : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  by_contra bad
  have small : S ≤ T.ker := by
    apply B.contained T.ker bad
    intro g x hx
    rw [LinearMap.mem_ker, eqv, LinearMap.mem_ker.mp hx, smul_zero]
  apply nonzero
  apply noFixed
  intro g
  have h := LinearMap.mem_ker.mp (small (B.diff g))
  rwa [map_sub, eqv, sub_eq_zero] at h

/-- U is the cohomology tower at the place being varied. The map res
restricts its classes to the profinite abelianization A, and q passes to the
quotient by invariant characters. Only the composite with q needs the
local fixed-vector test. -/
theorem tower {A C U : Type*} [AddCommGroup U] [Module k U]
    {φ : W} {S : Submodule k W} (B : Ball G φ S)
    (F : W →ₗ[k] U) (res : U →ₗ[k] (A → k)) (q : U →ₗ[k] V)
    (factor : ∀ u, res u = 0 → q u = 0)
    (eqv : ∀ (g : G) x, q (F (g • x)) = g • q (F x))
    (noFixed : ∀ y : V, (∀ g : G, g • y = y) → y = 0)
    (nonzero : q (F φ) ≠ 0)
    (large : ¬ Module.Finite k W) (proj : C → A) (onto : Function.Surjective proj) :
    Function.Injective F ∧ Function.Injective (res.comp F) ∧ Infinite A ∧ Infinite C := by
  have I := injective B (q.comp F) eqv noFixed nonzero
  have J : Function.Injective (res.comp F) := by
    intro x y eq
    apply I
    change q (F x) = q (F y)
    rw [← sub_eq_zero, ← map_sub]
    exact factor _ (by rw [map_sub, sub_eq_zero]; exact eq)
  have ia : Infinite A := by
    constructor
    intro small
    exact large (Module.Finite.of_injective (res.comp F) J)
  exact ⟨fun _ _ e => I (congrArg q e), J, ia, Infinite.of_surjective proj onto⟩

end ACSP.OnePlace
