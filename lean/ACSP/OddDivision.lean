import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

/-!
# The division-place argument of Proposition 4.10

Let p be the split auxiliary place and r a distinct odd division place.
One principal norm-one unit u at r suffices. Replace the averaging kernel
by the image of u - 1. A scalar matrix coefficient along the powers of u
cannot simultaneously have a constant nonzero first difference and odd period.

The arithmetic inputs (detection by restriction, the local Weil constituent
and the one-variable theorem on the definite quotient) are explicit below.
-/

namespace ACSP.OddDivision

/-- For the local group at r, perfectness and simplicity modulo the center
force an action killing any noncentral element to be trivial. -/
theorem trivial_of_noncentral {G L : Type*} [Group G] [Group L]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (ρ : G →* L) (r : G) (nc : r ∉ Subgroup.center G) (kill : ρ r = 1) :
    ∀ g, ρ g = 1 := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have norm := (inferInstance : ρ.ker.Normal).map q
    (QuotientGroup.mk'_surjective (Subgroup.center G))
  have top : ρ.ker.map q = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ norm with e | e
    · have m : q r ∈ ρ.ker.map q := ⟨r,kill,rfl⟩
      rw [e, Subgroup.mem_bot] at m
      exact (nc ((QuotientGroup.eq_one_iff r).mp m)).elim
    exact e
  have commute (x y : G) : Commute (ρ x) (ρ y) := by
    have m : q y ∈ ρ.ker.map q := by rw [top]; trivial
    obtain ⟨a,ha,eq⟩ := Subgroup.mem_map.mp m
    have central : a⁻¹*y ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (a⁻¹*y) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have H := congrArg ρ (Subgroup.mem_center_iff.mp central x)
    have ker : ρ a = 1 := ha
    change ρ x * ρ y = ρ y * ρ x
    simpa only [map_mul, map_inv, ker, inv_one, one_mul] using H
  have sub : commutator G ≤ ρ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact commute x y
  exact fun _ => sub Group.IsPerfect.mem_commutator

variable {k : Type*} [Field k] [CharP k 2]

/-- In characteristic two a sequence whose successive differences are
constant has period two. Returning to its initial value after an odd number
of steps therefore makes the difference zero. -/
theorem odd_period (a : ℕ → k) (c : k)
    (step : ∀ n, a (n+1) - a n = c)
    (period : ∃ m, Odd m ∧ a m = a 0) : c = 0 := by
  have two (n : ℕ) : a (n+2) = a n := by
    rw [sub_eq_iff_eq_add.mp (step (n+1)), sub_eq_iff_eq_add.mp (step n),
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have even (n : ℕ) : a (2*n) = a 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, two, ih]
  obtain ⟨_,⟨n,rfl⟩, h⟩ := period
  simpa only [h,even,sub_self] using (step (2*n)).symm

variable {T P G R X H Y : Type*} [Group T] [TopologicalSpace T] [Group P] [Group G]
  [Group R] [AddCommGroup X] [Module k X] [AddCommGroup H] [Module k H]
  [AddCommGroup Y] [Module k Y]

/-- T is the finite adelic norm-one group, Δ its rational subgroup, and
i embeds its p-factor. This is the conclusion needed from Lemma 4.8
on a single even one-variable model Y, only for the chosen unit u. -/
def Unary (Δ : Subgroup T) (i : P →* T) (u : T) (ω : P →* Y ≃ₗ[k] Y) : Prop :=
  ∀ f : Y →ₗ[k] T → k,
    (∀ y, IsLocallyConstant (f y)) →
    (∀ y δ, δ ∈ Δ → ∀ t, f y (δ*t) = f y t) →
    (∀ a y t, f (ω a y) t = f y (t*i a)) →
    ∀ y t, f y (t*u) = f y t

/-- An explicit scalar-valued function on the definite quotient, after
contracting restriction to the perpendicular by a linear functional. -/
def coefficient (τ : T →* X ≃ₗ[k] X) (res : X →ₗ[k] H)
    (ell : H →ₗ[k] k) (j : Y →ₗ[k] X) : Y →ₗ[k] T → k where
  toFun y t := ell (res (τ t (j y)))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [TopologicalSpace T] in
/-- The contradiction on a single translate of a vector of the unary model. -/
theorem restrict_zero (τ : T →* X ≃ₗ[k] X) (res : X →ₗ[k] H) (u : T)
    (period : ∀ z, ∃ m : ℕ, Odd m ∧ τ (u^m) z = z)
    (x : X) (diff : ∃ z, τ u z - z = x)
    (fixed : ∀ t, res (τ (t*u) x) = res (τ t x)) : res x = 0 := by
  obtain ⟨z,rfl⟩ := diff
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  let a (n : ℕ) := l (res (τ (u^n) z))
  have eq (n : ℕ) :
      res (τ (u^n) (τ u z - z)) = res (τ u z - z) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, fixed, ih]
  apply odd_period a
  · intro n
    simpa only [a, map_sub, pow_succ, map_mul, LinearEquiv.mul_apply]
      using congrArg l (eq n)
  · obtain ⟨m,hm,h⟩ := period z
    exact ⟨m,hm, by unfold a; rw [h,pow_zero,map_one]; rfl⟩

omit [CharP k 2] in
/-- Testing scalar coefficients is enough, even if H is infinite dimensional.
We do not have to express the restriction as a finite sum of tensors. -/
theorem fixed_on_restriction (τ : T →* X ≃ₗ[k] X) (res : X →ₗ[k] H)
    (Δ : Subgroup T) (i : P →* T) (u : T) (ω : P →* Y ≃ₗ[k] Y)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (unary : Unary Δ i u ω) (j : Y →ₗ[k] X)
    (equiv : ∀ a y, j (ω a y) = τ (i a) (j y)) :
    ∀ y t, res (τ (t*u) (j y)) = res (τ t (j y)) := by
  intro y t
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  apply unary (coefficient τ res l j) _ _ _ y t
  · intro v
    exact (smooth (j v)).comp (fun x => l (res x))
  · intro v δ hd t'
    change l (res (τ (δ*t') (j v))) = l (res (τ t' (j v)))
    rw [map_mul, LinearEquiv.mul_apply, rational δ hd]
  · intro a v t'
    change l (res (τ t' (j (ω a v)))) = l (res (τ (t'*i a) (j v)))
    rw [equiv, map_mul, LinearEquiv.mul_apply]

/-- A nonzero vector can be detected after translation away from p and r.
The translating operator then commutes with both local actions. -/
def Detect (τ : T →* X ≃ₗ[k] X) (i : P →* T) (u : T) (res : X →ₗ[k] H) : Prop :=
  ∀ x : X, x ≠ 0 → ∃ B : X →ₗ[k] X,
    (∀ a x, B (τ (i a) x) = τ (i a) (B x)) ∧
    (∀ x, B (τ u x) = τ u (B x)) ∧ res (B x) ≠ 0

/-- Here Ω c is the one-variable even model for the square class c.
A nonzero G-submodule contains the image of at least one such model. -/
def ContainsUnary {I : Type*} (ρ : G →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X)
    (i : P →* T) (Ω : I → P →* Y ≃ₗ[k] Y) : Prop :=
  ∀ W : Submodule k X, W ≠ ⊥ → (∀ g x, x ∈ W → ρ g x ∈ W) →
    ∃ c : I, ∃ j : Y →ₗ[k] X,
      (∀ a y, j (Ω c a y) = τ (i a) (j y)) ∧
      (∀ y, j y ∈ W) ∧ ∃ y, j y ≠ 0

/-- The division case of the assertion (1-E)X = 0. The compact group
average E is unnecessary when one tests a single principal unit at a time. -/
theorem unit_fixes {I : Type*} (ρ : G →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X)
    (res : X →ₗ[k] H) (Δ : Subgroup T) (i : P →* T) (u : T)
    (Ω : I → P →* Y ≃ₗ[k] Y)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (period : ∀ z, ∃ m : ℕ, Odd m ∧ τ (u^m) z = z)
    (comm : ∀ g, Commute (ρ g) (τ u))
    (detect : Detect τ i u res) (models : ContainsUnary ρ τ i Ω)
    (unary : ∀ c, Unary Δ i u (Ω c)) : τ u = 1 := by
  let D : X →ₗ[k] X := (τ u).toLinearMap - LinearMap.id
  have applyD (x : X) : D x = τ u x - x := rfl
  by_contra bad
  have ne : D.range ≠ ⊥ := by
    intro bot
    apply bad
    ext x
    have m : D x ∈ D.range := ⟨x,rfl⟩
    rw [bot, Submodule.mem_bot, applyD, sub_eq_zero] at m
    exact m
  have stable : ∀ g x, x ∈ D.range → ρ g x ∈ D.range := by
    rintro g _ ⟨x,rfl⟩
    refine ⟨ρ g x, ?_⟩
    have eq : ρ g (τ u x) = τ u (ρ g x) := congrArg (fun f : X ≃ₗ[k] X => f x) (comm g).eq
    rw [applyD, applyD, map_sub, eq]
  obtain ⟨c,j,hj,range,y,hy⟩ := models D.range ne stable
  obtain ⟨B,localP,localR,hit⟩ := detect (j y) hy
  have eqv : ∀ a v, B.comp j (Ω c a v) = τ (i a) (B.comp j v) := by
    intro a v
    simp only [LinearMap.comp_apply, hj, localP]
  have fixed := fixed_on_restriction τ res Δ i u (Ω c) smooth rational (unary c)
    (B.comp j) eqv y
  apply hit
  apply restrict_zero τ res u period _ _ fixed
  obtain ⟨z,hz⟩ := range y
  refine ⟨B z, ?_⟩
  rw [LinearMap.comp_apply, ← hz, applyD, map_sub, localR]

omit [CharP k 2] [TopologicalSpace T] in
/-- Proposition 4.1 gives a detecting translate with arbitrarily small local
components. Both of those components can be discarded by smoothness. -/
theorem detect_of_near [TopologicalSpace G] [TopologicalSpace R] {Away : Type*}
    (ρ : G →* X ≃ₗ[k] X) (σ : R →* X ≃ₗ[k] X) (B : Away → X →ₗ[k] X)
    (τ : T →* X ≃ₗ[k] X) (i : P →* T) (u : T) (res : X →ₗ[k] H)
    (smG : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (smR : ∀ x, IsLocallyConstant (fun r => σ r x))
    (awayP : ∀ b a x, B b (τ (i a) x) = τ (i a) (B b x))
    (awayR : ∀ b x, B b (τ u x) = τ u (B b x))
    (near : ∀ x : X, x ≠ 0 → ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∀ V : Set R, IsOpen V → 1 ∈ V →
        ∃ g ∈ U, ∃ r ∈ V, ∃ b : Away, res (B b (ρ g (σ r x))) ≠ 0) :
    Detect τ i u res := by
  intro x hx
  obtain ⟨g,hg,r,hr,b,d⟩ := near x hx _ ((smG x).isOpen_fiber x) (by simp)
    _ ((smR x).isOpen_fiber x) (by simp)
  change ρ g x = x at hg
  change σ r x = x at hr
  rw [hr, hg] at d
  exact ⟨B b, awayP b, awayR b, d⟩

/-- The odd ramified place excludes X. Here G is the split symplectic group
at p, R the isometry group at r, and r₀ the image of u in R. -/
theorem exclude {I : Type*} [Group.IsPerfect R] [IsSimpleGroup (R ⧸ Subgroup.center R)]
    (ρ : G →* X ≃ₗ[k] X) (σ : R →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X)
    (res : X →ₗ[k] H) (Δ : Subgroup T) (i : P →* T) (u : T)
    (Ω : I → P →* Y ≃ₗ[k] Y) (r₀ : R) (nc : r₀ ∉ Subgroup.center R)
    (agree : σ r₀ = τ u)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (period : ∀ z, ∃ m : ℕ, Odd m ∧ τ (u^m) z = z)
    (comm : ∀ g, Commute (ρ g) (τ u))
    (detect : Detect τ i u res) (models : ContainsUnary ρ τ i Ω)
    (unary : ∀ c, Unary Δ i u (Ω c))
    (noFixed : ∀ x, (∀ r, σ r x = x) → x = 0) : ∀ x : X, x = 0 := by
  have kill := agree.trans (unit_fixes ρ τ res Δ i u Ω smooth rational period comm
    detect models unary)
  intro x
  apply noFixed
  intro r
  rw [trivial_of_noncentral σ r₀ nc kill r]
  rfl

end ACSP.OddDivision
