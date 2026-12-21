import ACSP.PerpendicularShear
import ACSP.BallFrobenius

/-!
# A nonconstant coefficient satisfying one set of ball relations

The direct sum of Weil models is used only at the place in question.
In each nonzero coordinate suppose the original vector satisfies the
relations of the corresponding ball for the last axis. Those relations
hold on the entire orbit under the perpendicular. Separate the
parameters in this orbit and contract by a linear functional.
-/
namespace ACSP.Balls
open Matrix Sp Sp.Line Weil
noncomputable section
variable {P k V H T C I Y : Type} [Field P] [CharZero P] [Field k]
    [TopologicalSpace P] [IsTopologicalRing P] [Finite C]
    [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
    [AddCommGroup Y] [Module k Y] [Group T] {ψ : P → kˣ} {c : C → P}
    {μ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    {M : ∀ l, ThreeVariables ψ (c l)}
    {τ : T →* V ≃ₗ[k] V} {res : V →ₗ[k] H}
    {ρ : GroupSp (Fin 2) P →* H ≃ₗ[k] H} {x : V} {t u : T}
    {a : SL P →* GroupSp (Fin 3) P} {i : SL P →* T}

theorem one_ball (D : Coordinates I μ (fun l => (M l).ω)) (d : CharacterData ψ)
    (distinct : ∀ i j, i ≠ j → ∀ a b : P, a ≠ 0 → b ≠ 0 → c i * a^2 ≠ c j * b^2)
    (first : ∀ g, τ (i g) = μ (a g))
    (comm : ∀ t g, Commute (τ t) (μ (extendPair 2 P g)))
    (eq : ∀ g y, res (μ (extendPair 2 P g) y) = ρ g (res y))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (ω : C → SL P →* Y ≃ₗ[k] Y) (ball : Y)
    (initial : ∀ j, D.p j x ≠ 0 → satisfies ((M (D.parameter j)).ω.comp a)
      (D.p j x) (ω (D.parameter j)) ball) :
    ∃ l, (∃ j, D.parameter j = l ∧ D.p j x ≠ 0) ∧ ∃ f : H →ₗ[k] k, (f ∘ restriction τ res x) ∈ relations i (ω l) ball ∧
      Varies (f ∘ restriction τ res x) := by
  let σ := μ.comp (extendPair 2 P)
  have : Group.IsPerfect (GroupSp (Fin 2) P) := Sp.perfect
  have : IsSimpleGroup (GroupSp (Fin 2) P ⧸ Subgroup.center (GroupSp (Fin 2) P)) :=
    Sp.simple
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have lc : IsLocallyConstant (fun z : I × P × P × P => D.parameter z.1) :=
    (IsLocallyConstant.of_discrete D.parameter).comp_continuous continuous_fst
  obtain ⟨h,he⟩ := perpendicular_shear (1:P)
  obtain ⟨l,z,mem,seen,off⟩ := single (σ := σ) comm eq fixed ne (evaluate D) (detects D)
    _ lc (compact_eval D) h (shear_noncentral he) (separate_parameters D d distinct he x)
  have inj (v : V) (h : ∀ j, D.p j v = 0) : v = 0 := by
    by_contra nz
    obtain ⟨j,nj⟩ := D.detect v nz
    exact nj (h j)
  have stable (j v) (hv : D.p j v = 0) (g) : D.p j ((τ.comp i) g v) = 0 := by
    rw [MonoidHom.comp_apply,first,D.equiv,hv,map_zero]
  have perp (j v) (hv : D.p j v = 0) (g) : D.p j (σ g v) = 0 := by
    rw [show σ g = μ (extendPair 2 P g) from rfl,D.equiv,hv,map_zero]
  have match_label (j) (nz : D.p j z ≠ 0) : D.parameter j = l := by
    by_contra bad
    exact nz (Subtype.ext (funext (fun y => off (j,y) bad)))
  have active : ∃ j, D.parameter j = l ∧ D.p j x ≠ 0 := by
    have nz : z ≠ 0 := by intro e; exact seen (by rw [e,map_zero])
    obtain ⟨j,nj⟩ := D.detect z nz
    refine ⟨j,match_label _ nj,fun hj => nj ?_⟩
    refine (show orbit σ x ≤ (D.p j).ker from ?_) mem
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact perp j x hj g
  refine ⟨l,active,coefficient (σ := σ) comm eq mem seen ?_⟩
  apply inherit_relations (τ.comp i) (fun g r => comm (i g) r) D.p inj stable perp mem
  intro j nz s b zero
  have same := match_label j nz
  by_cases hx : D.p j x = 0
  · simp only [map_sum,map_smul,stable j x hx,smul_zero,Finset.sum_const_zero]
  rw [← same] at zero
  simpa only [map_sum,map_smul,MonoidHom.comp_apply,first,D.equiv] using
    initial j hx s b zero

end
end ACSP.Balls
