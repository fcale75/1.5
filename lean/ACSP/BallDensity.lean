import ACSP.RecurrentBall
import ACSP.UpperDensity

/-!
# Lemma 4.11 with natural density

Only a cofinite set of integral invariances is needed. The family of
allowed places can itself have merely positive upper density.
-/
namespace ACSP.Balls
open Sp Sp.Line Sp.Jacobi Matrix Filter Topology
noncomputable section
variable {k V H T : Type} [Field k] [Group T] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    {τ : T →* V ≃ₗ[k] V} {res : V →ₗ[k] H} {x : V} {t u : T}
variable {J : Type} {F : J → Type} [∀ j, NontriviallyNormedField (F j)]
    [∀ j, CharZero (F j)] [∀ j, ProperSpace (F j)] [∀ j, CompleteSpace (F j)]
    [∀ j, TotallyDisconnectedSpace (F j)] [TopologicalSpace T] {Δ : Subgroup T}

theorem positive_ball (C : Counting J) (many : C.Positive Set.univ) (D : ∀ j, Local k T (F j))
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
    (sph : ∀ᶠ j in cofinite, AxisFixed (D j).d.O (D j).a (μ j) x) :
    ∃ b : T → k, IsLocallyConstant b ∧ (∀ δ ∈ Δ, ∀ y, b (δ*y) = b y) ∧
      Varies b ∧ (∀ y, b y ^ 4 = b y) ∧
      C.Positive {j | ∃ U, UnitBall (D j).i (D j).a (D j).axis (D j).d (D j).cl U ∧ b ∈ U} := by
  have := C.neBot.mpr many
  obtain ⟨b,localB,invB,var,small,hit⟩ := recurrent_ball C.full D μ ρ sm inv rank first
    comm eq fixed lc rat ne fin (sph.filter_mono C.le_cofinite).frequently
  exact ⟨b,localB,invB,var,small,C.frequently.mp hit⟩

end
end ACSP.Balls
