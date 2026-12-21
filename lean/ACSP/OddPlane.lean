import ACSP.OddRamification
import ACSP.ScalarCore

/-!
# The odd division-place argument from the rank bound

The conclusion is vanishing in every coefficient characteristic.
The local inputs are operator formulas, independent of the original
representation. The arithmetic hypotheses of the definite quotient
and the detection and fixed-vector hypotheses are still required.
-/
namespace ACSP.OddDivision
open Axis Weil Filter Topology Sp Slices

variable {P k C Y Z S : Type*} [Field P] [Field k] [TopologicalSpace P]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module P Z] [TopologicalSpace Z]
    [Group S] {ψ : P → kˣ} {c : C → P} {a : S →* GroupSp (Fin 3) P}

/-- In characteristic two the same realization of the scalar Weil
model is used for both the embedding and the simple submodule.
The functions in the core are even under simultaneous negation,
so an even slice at z has identical values at −z. -/
structure PlaneModels (ψ : P → kˣ) (c : C → P) (a : S →* GroupSp (Fin 3) P)
    (Y Z : Type*) [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module P Z]
    [TopologicalSpace Z] where
  e : (P × Z) ≃ₗ[P] Col P
  ec : Continuous e
  ei : Continuous e.symm
  ω : C → GroupSp (Fin 3) P →* Y ≃ₗ[k] Y
  M : ∀ j, ScalarModel ψ (c j) (ω j)
  cp : ∀ j y, IsCompact (Function.support ((M j).val y))
  Ω : C → S →* EvenSpace k P ≃ₗ[k] EvenSpace k P
  plane : ∀ j g w z (y : EvenSpace k P), (∀ t, (M j).val w (e (t,z)) = y.val t) →
    (∀ t, (M j).val w (e (t,-z)) = y.val t) →
    ∀ t, (M j).val (ω j (a g) w) (e (t,z)) = (Ω j g y).val t

variable [NeZero (2 : P)] [IsTopologicalRing P] [LocallyCompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P] [NeBot (𝓝[≠] (0 : P × Z))]

theorem PlaneModels.slice [CharP k 2] (B : PlaneModels ψ c a Y Z)
    (D : CharacterData ψ) (j : C) (nz : c j ≠ 0) :
    Axis.Slice a (B.Ω j) ((B.M j).model D nz (B.cp j) B.e B.ec B.ei).coreAction := by
  let M := (B.M j).model D nz (B.cp j) B.e B.ec B.ei
  intro g f z y h t
  have ev (v : Core k (P × Z)) (x) : (B.M j).val (M.embed v) (B.e x) = v.val x :=
    congrFun (M.embed_val v) x
  change (M.coreAction (a g) f).val (t,z) = _
  rw [← ev,M.embed_equivariant]
  refine B.plane j g (M.embed f) z y (fun s => (ev _ _).trans (h s)) ?_ t
  intro s
  rw [ev]
  have e := f.property.2.2.1 (-s,z)
  rw [Prod.neg_mk,neg_neg] at e
  exact e.trans ((h (-s)).trans (y.property.2.2.1 s))

variable {X H E L Q W T R A N : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup H] [Module k H]
    [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup E] [AddCommGroup W] [Module k W]
    [Group T] [TopologicalSpace T] [Group R]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CommGroup N]
    [IsAlgClosed k] [Finite C] [ContinuousInv₀ P] [NeBot (𝓝[≠] (0 : P))]
    [Nontrivial Z] [LocallyCompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] [ContinuousNeg Z]
    [Group.IsPerfect S] [IsSimpleGroup (S ⧸ Subgroup.center S)]
    [Group.IsPerfect R] [IsSimpleGroup (R ⧸ Subgroup.center R)]

theorem vanishing (D : CharacterData ψ) (ℓ : ℕ) [CharP k ℓ]
    (ρ : GroupSp (Fin 3) P →* X ≃ₗ[k] X)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (sm : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (rank : ∀ v M, M.IsSymm → freq D.add ρ M v → M.rank ≤ 1)
    (nz : ∀ j, c j ≠ 0) (reps : ∀ b : P, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = c j * s^2)
    (force : SmallRank D ρ → (∀ v, (∀ g, ρ g v = v) → v = 0) → ∀ x : X, x ≠ 0 → ℓ = 2)
    (U : ℓ = 2 → ∀ j, SliceModel ψ 0 1 (c j) E L Q W)
    (origin : ∀ h j, (U h j).AtOrigin)
    (B : ℓ = 2 → PlaneModels ψ c a Y Z)
    (σ : R →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X)
    (res : X →ₗ[k] H) (Δ : Subgroup T) (i : S →* T)
    (u : T) (principal : Principal u)
    (r₀ : R) (nc : r₀ ∉ Subgroup.center R) (agree : σ r₀ = τ u)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (comm : ∀ g, Commute (ρ g) (τ u))
    (apart : ∀ g, u*i g = i g*u) (first : ∀ g, ρ (a g) = τ (i g))
    (detect : Detect τ i u res)
    (noFixed : ∀ x, (∀ r, σ r x = x) → x = 0)
    (ν : A →* N) (Γ : Subgroup A) (e : T →* A)
    (ap : ClassSet.Approximation e i Δ Γ)
    (data : ∀ h j, Definite P ν Γ Δ e i u ((B h).Ω j)) : ∀ x : X, x = 0 := by
  intro x
  by_contra nx
  have small := of_rank_bound D ρ t tk lim sm rank
  have two := force small fixed x nx
  let _ : CharP k 2 := two ▸ (inferInstance : CharP k ℓ)
  let b := B two
  obtain ⟨coords⟩ := small.coordinates fixed nz reps b.ω b.M
    (fun j => (U two j).stab small (nz j) (origin two j))
  exact nx (no_classes ρ σ τ res Δ i a u principal r₀ nc agree smooth rational comm apart first
    detect noFixed b.ω (fun j => (b.M j).model D (nz j) (b.cp j) b.e b.ec b.ei)
    coords b.Ω (fun j => b.slice D j (nz j)) ν Γ e ap (data two) x)

end ACSP.OddDivision
