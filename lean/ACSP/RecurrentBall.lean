import ACSP.NormalizedParameters
import ACSP.CanonicalTwo
import ACSP.CanonicalThree

/-!
# A single ball on a set of places of positive upper density

The place filter can be the filter of sets of density one. We use
only its finite intersection property. At each allowed place the
additive character, integral subgroup, and two commuting factors
of the restriction are specified independently of the chosen vector.
-/
namespace ACSP.Balls
open Sp Sp.Line Sp.Jacobi Matrix Filter Topology
noncomputable section
variable {P k V H T : Type} [Field k] [Group T]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]

structure Local (k T P : Type) [Field k] [Group T] [Field P] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] where
  ψ : P → kˣ
  d : CharacterData ψ
  [ring : IsLocalRing d.O]
  cl : IsClopen (d.O : Set P)
  triv : ∀ r ∈ d.O, ψ r = 1
  half : (2:P)⁻¹ ∈ d.O
  m : ℕ
  nonzero : (m:k) ≠ 0
  lim : Tendsto (fun n : ℕ => (m:P)^n) atTop (𝓝 0)
  i : SL P →* T
  a : SL P →* GroupSp (Fin 3) P
  axis : ActsOnPair 2 a

attribute [instance] Local.ring

namespace Local
variable [NontriviallyNormedField P] [CharZero P] [ProperSpace P] [TotallyDisconnectedSpace P]
  (D : Local k T P)

theorem base : Sp.Parameter.Base D.d.O D.ψ := by
  refine ⟨D.d.add,⟨?_,D.cl.2⟩,D.triv,fun a h => D.d.conductor a (fun b => h b b.property),D.half⟩
  have cp : IsCompact (D.d.O : Set P) := isCompact_iff_compactSpace.mpr D.d.compact
  obtain ⟨C,bound⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := P)).continuousOn
  intro x hx
  by_contra! big
  have grow := tendsto_pow_atTop_atTop_of_one_lt big
  obtain ⟨n,hn⟩ := (grow.eventually (eventually_gt_atTop C)).exists
  exact hn.not_ge (by simpa only [id_eq,norm_pow] using bound _ (D.d.O.pow_mem hx n))

variable [CharP k 2]

def two (c : P) (nc : c ≠ 0) : WeilCover D.d.lc c (GroupSp (Fin 2) P) :=
  D.base.two D.d.lc (Units.mk0 c nc)

def three (c : P) (nc : c ≠ 0) : ThreeVariables D.ψ c :=
  D.base.three (Units.mk0 c nc)

end Local

variable [CharP k 2] [IsAlgClosed k] {τ : T →* V ≃ₗ[k] V} {res : V →ₗ[k] H}
    {x : V} {t u : T}

theorem Local.admissible [NontriviallyNormedField P] [CharZero P] [ProperSpace P]
    [CompleteSpace P] [TotallyDisconnectedSpace P] (D : Local k T P)
    (μ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (ρ : GroupSp (Fin 2) P →* H ≃ₗ[k] H)
    (sm : ∀ v, IsLocallyConstant (fun g => μ g v))
    (inv : ∀ v, (∀ g, μ g v = v) → v = 0)
    (rank : ∀ v X, X.IsSymm → freq D.d.add μ X v → X.rank ≤ 1)
    (first : ∀ g, τ (D.i g) = μ (D.a g))
    (comm : ∀ y g, Commute (τ y) (μ (extendPair 2 P g)))
    (eq : ∀ g y, res (μ (extendPair 2 P g) y) = ρ g (res y))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (sph : AxisFixed D.d.O D.a μ x) :
    ∃ U, UnitBall D.i D.a D.axis D.d D.cl U ∧ Admissible (restriction τ res x) U := by
  have : IsTopologicalGroup (GroupSp (Fin 2) P) := Sp.Parameter.Base.topology _ _
  obtain ⟨R⟩ := local_representatives D.d D.cl
  have nz (j : R.values) := R.nonzero _ j.property
  have two : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  exact from_rank D.d D.cl D.triv D.half nz (fun j => R.normal _ j.property)
    R.distinct R.covers (fun j => (D.two _ (nz j)).model)
    (fun j => (D.two _ (nz j)).at_origin two) (fun j => D.three _ (nz j))
    D.m D.nonzero D.lim sm inv rank D.axis first comm eq fixed ne sph

variable {J : Type} {F : J → Type} [∀ j, NontriviallyNormedField (F j)]
    [∀ j, CharZero (F j)] [∀ j, ProperSpace (F j)] [∀ j, CompleteSpace (F j)]
    [∀ j, TotallyDisconnectedSpace (F j)] [TopologicalSpace T] {Δ : Subgroup T}

theorem recurrent_ball (L : Filter J) (D : ∀ j, Local k T (F j))
    (μ : ∀ j, GroupSp (Fin 3) (F j) →* V ≃ₗ[k] V)
    (ρ : ∀ j, GroupSp (Fin 2) (F j) →* H ≃ₗ[k] H)
    (sm : ∀ j v, IsLocallyConstant (fun g => μ j g v))
    (inv : ∀ j v, (∀ g, μ j g v = v) → v = 0)
    (rank : ∀ j v X, X.IsSymm → freq (D j).d.add (μ j) X v → X.rank ≤ 1)
    (first : ∀ j g, τ ((D j).i g) = μ j ((D j).a g))
    (comm : ∀ j y g, Commute (τ y) (μ j (extendPair 2 (F j) g)))
    (eq : ∀ j g y, res (μ j (extendPair 2 (F j) g) y) = ρ j g (res y))
    (fixed : ∀ j v, (∀ g, ρ j g v = v) → v = 0)
    (lc : ∀ y, IsLocallyConstant (fun t => τ t y))
    (rat : ∀ δ ∈ Δ, ∀ y, res (τ δ y) = res y)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (fin : (Set.range (restriction τ res x)).Finite)
    (sph : ∃ᶠ j in L, AxisFixed (D j).d.O (D j).a (μ j) x) :
    ∃ b : T → k, IsLocallyConstant b ∧ (∀ δ ∈ Δ, ∀ y, b (δ*y) = b y) ∧
      Varies b ∧ (∀ y, b y ^ 4 = b y) ∧
      ∃ᶠ j in L, ∃ U, UnitBall (D j).i (D j).a (D j).axis (D j).d (D j).cl U ∧ b ∈ U := by
  obtain ⟨b,⟨a,rfl⟩,var,small,hit⟩ := recurrent fin L
    (fun j => UnitBall (D j).i (D j).a (D j).axis (D j).d (D j).cl)
    (sph.mono fun j hj => (D j).admissible (μ j) (ρ j) (sm j) (inv j) (rank j)
      (first j) (comm j) (eq j) (fixed j) ne hj)
  refine ⟨_,((lc x).comp res).comp a,?_,var,small,hit⟩
  intro δ h y
  change a (res (τ (δ*y) x)) = a (res (τ y x))
  rw [map_mul,LinearEquiv.mul_apply,rat δ h]

end
end ACSP.Balls

