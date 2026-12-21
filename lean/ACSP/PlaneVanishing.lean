import ACSP.IntegralLevi
import ACSP.OddPlane

/-!
# Vanishing on the quaternionic plane before selecting a split place

All original actions are restrictions of a single action of the finite
adelic group G. The submodule and the place used in the rank argument
are chosen in the proof. The axis is chosen before either of them.
-/
namespace ACSP.OddDivision
open Sp Filter Topology

/-- The arithmetic and model inputs do not depend on a character of
the congruence kernel or on a selected subrepresentation. -/
structure PlaneData.{u} (ℓ : ℕ) (k G P I C E L Q W Y Z S R T A N : Type*)
    [Field k] [Group G] [Field P] [TopologicalSpace P]
    [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module P Z] [TopologicalSpace Z] [Group S] [Group R]
    [Group T] [TopologicalSpace T] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup N] where
  -- One rational prime, with local field P at every place above it.
  J : Factors P G I
  t : ℕ
  ht : (t : P) ≠ 0
  tk : (t : k) ≠ 0
  lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0)
  ψ : P → kˣ
  D : CharacterData ψ
  c : C → P
  nz : ∀ j, c j ≠ 0
  reps : ∀ b : P, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = c j * s^2
  force : ∀ {X : Type u} [AddCommGroup X] [Module k X] (ρ : GroupSp (Fin 3) P →* X ≃ₗ[k] X),
    SmallRank D ρ → (∀ x, (∀ g, ρ g x = x) → x = 0) → ∀ x : X, x ≠ 0 → ℓ = 2
  U : ℓ = 2 → ∀ j, SliceModel ψ 0 1 (c j) E L Q W
  origin : ∀ h j, (U h j).AtOrigin
  -- The norm-one group T of the first axis and the division place R.
  τ : T →* G
  σ : R →* G
  i : I → S →* T
  a : I → S →* GroupSp (Fin 3) P
  first : ∀ j g, J.j j (a j g) = τ (i j g)
  u : T
  principal : Principal u
  r₀ : R
  nc : r₀ ∉ Subgroup.center R
  agree : σ r₀ = τ u
  comm : ∀ j g, Commute (J.j j g) (τ u)
  apart : ∀ j g, u*i j g = i j g*u
  B : ℓ = 2 → ∀ j, PlaneModels ψ c (a j) Y Z
  -- The definite class set.
  Δ : Subgroup T
  ν : A →* N
  Γ : Subgroup A
  e : T →* A
  ap : ∀ j, ClassSet.Approximation e (i j) Δ Γ
  data : ∀ h j l, Definite P ν Γ Δ e (i j) u ((B h j).Ω l)

universe u
variable {V : Type u} {k G P I C E L Q W Y Z S R T A N H : Type*}
    [Field k] [Group G] [Field P] [TopologicalSpace P]
    [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module P Z] [TopologicalSpace Z] [Group S] [Group R]
    [Group T] [TopologicalSpace T] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup N] [AddCommGroup V] [Module k V]
    [AddCommGroup H] [Module k H] {ℓ : ℕ}

theorem smooth_restriction {F : Type*} [Group F] [TopologicalSpace F]
    {ρ : G →* V ≃ₗ[k] V} {M : Submodule k V} (stable : ∀ g y, y ∈ M → ρ g y ∈ M)
    (f : F →* G) (sm : ∀ x, IsLocallyConstant (fun h => ρ (f h) x)) (v : M) :
    IsLocallyConstant (fun h => ((Shear.restrict ρ M stable).comp f) h v) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sm v.val) a] with b e
  exact Subtype.ext e

theorem fixed_restriction {F : Type*} [Group F]
    {ρ : G →* V ≃ₗ[k] V} {M : Submodule k V} (stable : ∀ g y, y ∈ M → ρ g y ∈ M)
    (f : F →* G) (fixed : ∀ x, (∀ g, ρ (f g) x = x) → x = 0) (v : M)
    (hv : ∀ h, ((Shear.restrict ρ M stable).comp f) h v = v) : v = 0 :=
  Subtype.ext (fixed v.val (fun h => congrArg Subtype.val (hv h)))

namespace PlaneData
variable (d : PlaneData.{u} ℓ k G P I C E L Q W Y Z S R T A N) (ρ : G →* V ≃ₗ[k] V)

/-- Detect each vector by restriction after a translate with the two
specified local components removed. -/
def Away (res : V →ₗ[k] H) : Prop :=
  ∀ j x, x ≠ 0 → ∃ b : G, (∀ g, Commute b (d.J.j j g)) ∧
    Commute b (d.τ d.u) ∧ res (ρ b x) ≠ 0

theorem detect {res : V →ₗ[k] H} (away : d.Away ρ res)
    {M : Submodule k V} (stable : ∀ g y, y ∈ M → ρ g y ∈ M) (j : I) :
    Detect ((Shear.restrict ρ M stable).comp d.τ) (d.i j) d.u (res.comp M.subtype) := by
  intro x nx
  obtain ⟨b,split,division,seen⟩ := away j x.val (fun z => nx (Subtype.ext z))
  let μ := Shear.restrict ρ M stable
  refine ⟨(μ b).toLinearMap,?_,?_,seen⟩
  · intro g y
    change μ b (μ (d.τ (d.i j g)) y) = μ (d.τ (d.i j g)) (μ b y)
    rw [← d.first,← LinearEquiv.mul_apply,(Commute.map (split _) μ).eq,LinearEquiv.mul_apply]
  · intro y
    change μ b (μ (d.τ d.u) y) = μ (d.τ d.u) (μ b y)
    rw [← LinearEquiv.mul_apply,(Commute.map division μ).eq,LinearEquiv.mul_apply]

variable [IsTopologicalRing P] [T2Space P]

noncomputable def coordinates :=
  let _ := d.D.compact
  d.J.coordinates d.D.add (integral_units d.D.O d.t d.lim)

variable [CharP k ℓ] [IsAlgClosed k] [Fintype I] [Finite C]
    [NeZero (2 : P)] [ContinuousInv₀ P] [LocallyCompactSpace P]
    [TotallyDisconnectedSpace P] [NeBot (𝓝[≠] (0 : P))] [NeBot (𝓝[≠] (0 : P × Z))]
    [IsTopologicalGroup E] [Nontrivial Z] [LocallyCompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] [ContinuousNeg Z]
    [Group.IsPerfect S] [IsSimpleGroup (S ⧸ Subgroup.center S)]
    [Group.IsPerfect R] [IsSimpleGroup (R ⧸ Subgroup.center R)]

theorem vanishing (res : V →ₗ[k] H)
    (sm : ∀ j x, IsLocallyConstant (fun g => ρ (d.J.j j g) x))
    (smooth : ∀ x, IsLocallyConstant (fun t => ρ (d.τ t) x))
    (fixed : ∀ j x, (∀ g, ρ (d.J.j j g) x = x) → x = 0)
    (div : ∀ x, (∀ r, ρ (d.σ r) x = x) → x = 0)
    (rational : ∀ δ ∈ d.Δ, ∀ x, res (ρ (d.τ δ) x) = res x)
    (away : d.Away ρ res) (exclude : Shear.Exclusion ρ d.coordinates) :
    ∀ x : V, x = 0 := by
  intro x
  by_contra nx
  let _ := d.D.compact
  obtain ⟨j,M,ne,stable,rank⟩ := d.J.choose ρ d.D.add d.t d.ht d.tk d.lim
    (integral_compact d.D.O) (integral_units d.D.O d.t d.lim) d.D.lc sm exclude x nx
  let μ := Shear.restrict ρ M stable
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have zero := OddDivision.vanishing d.D ℓ (μ.comp (d.J.j j)) d.t d.tk d.lim
    (smooth_restriction stable _ (sm j)) (fixed_restriction stable _ (fixed j)) rank
    d.nz d.reps (d.force _) d.U d.origin (fun h => d.B h j) (μ.comp d.σ) (μ.comp d.τ)
    (res.comp M.subtype) d.Δ (d.i j) d.u d.principal d.r₀ d.nc (congrArg μ d.agree)
    (smooth_restriction stable _ smooth) (fun δ h y => rational δ h y.val)
    (fun g => (d.comm j g).map μ) (d.apart j) (fun g => congrArg μ (d.first j g))
    (d.detect ρ away stable j) (fixed_restriction stable _ div)
    d.ν d.Γ d.e (d.ap j) (fun h => d.data h j)
  exact nv (congrArg Subtype.val (zero ⟨v,hv⟩))

end PlaneData
end ACSP.OddDivision
