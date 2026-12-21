import ACSP.SphericalBall

/-!
# Lemma 4.11 at a good place

Start from rank at most one and the absence of local fixed vectors.
The Weil model inputs are the same as in the first-place proof.
A nonconstant contraction satisfies the relations of a ball for
a unit parameter. This conclusion includes stability under fourth
powers for the entire subspace of functions satisfying those relations.
-/
namespace ACSP.Balls
open Matrix Sp Sp.Line Weil Axis Filter Topology
noncomputable section

variable {k H T : Type} [Field k] [Group T] [AddCommGroup H] [Module k H]

def Admissible (f : T → H) (U : Submodule k (T → k)) : Prop :=
  (∀ b ∈ U, (fun t => b t ^ 4) ∈ U) ∧
  ∃ u : H → k, u ∘ f ∈ U ∧ Varies (u ∘ f)

omit [Group T] [AddCommGroup H] [Module k H] in
theorem recurrent [CharP k 2] {J : Type} {f : T → H} (fin : (Set.range f).Finite)
    (L : Filter J) (target : J → Submodule k (T → k) → Prop)
    (many : ∃ᶠ j in L, ∃ U, target j U ∧ Admissible f U) :
    ∃ b : T → k, (∃ a : H → k, b = a ∘ f) ∧ Varies b ∧ (∀ t, b t ^ 4 = b t) ∧
      ∃ᶠ j in L, ∃ U, target j U ∧ b ∈ U := by
  classical
  let good := fun j => ∃ U, target j U ∧ Admissible f U
  let W := fun j => if h : good j then h.choose else ⊥
  have hit : ∃ᶠ j in L, Admissible f (W j) := many.mono (fun j h => by
    rw [show W j = (show good j from h).choose from dite_eq_left h]
    exact h.choose_spec.2)
  obtain ⟨b,factor,var,small,used⟩ := finite_choice fin L W hit
  refine ⟨b,factor,var,small,used.mono ?_⟩
  intro j hj
  by_cases h : good j
  · rw [show W j = h.choose from dite_eq_left h] at hj
    exact ⟨_,h.choose_spec.1,hj⟩
  rw [show W j = ⊥ from dite_eq_right h,Submodule.mem_bot] at hj
  obtain ⟨x,y,ne⟩ := var
  exact (ne (by rw [hj]; rfl)).elim

variable {P V C I : Type} [Field P] [CharZero P]
    [TopologicalSpace P] [IsTopologicalRing P] [Finite C]
    [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [AddCommGroup V] [Module k V] [IsAlgClosed k] [CharP k 2]
    {ψ : P → kˣ} {c : C → P} {μ : GroupSp (Fin 3) P →* V ≃ₗ[k] V}
    {τ : T →* V ≃ₗ[k] V} {res : V →ₗ[k] H}
    {ρ : GroupSp (Fin 2) P →* H ≃ₗ[k] H} {x : V} {t u : T}
    {a : SL P →* GroupSp (Fin 3) P} {i : SL P →* T}

theorem from_coordinates (d : CharacterData ψ) [IsLocalRing d.O] (cl : IsClopen (d.O : Set P))
    (triv : ∀ r ∈ d.O, ψ r = 1) (half : (2:P)⁻¹ ∈ d.O)
    (nz : ∀ j, c j ≠ 0) (norm : ∀ j y, c j*y^2 ∈ d.O ↔ y ∈ d.O)
    (distinct : ∀ i j, i ≠ j → ∀ a b : P, a ≠ 0 → b ≠ 0 → c i * a^2 ≠ c j * b^2)
    (M : ∀ l, ThreeVariables ψ (c l))
    (D : Coordinates I μ (fun l => (M l).ω))
    (ha : ActsOnPair 2 a) (first : ∀ g, τ (i g) = μ (a g))
    (comm : ∀ t g, Commute (τ t) (μ (extendPair 2 P g)))
    (eq : ∀ g y, res (μ (extendPair 2 P g) y) = ρ g (res y))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (sph : AxisFixed d.O a μ x) :
    let _ := d.compact
    ∃ l, (c l)⁻¹ ∈ d.O ∧ Admissible (restriction τ res x)
      (relations i ((M l).unary d (nz l) ha) (ball k d.O cl)) := by
  let _ := d.compact
  have fix (j) : AxisFixed d.O a (M (D.parameter j)).ω (D.p j x) := by
    exact ⟨fun r hr => by rw [← D.equiv,sph.1 r hr],by rw [← D.equiv,sph.2.1],
      by rw [← D.equiv,sph.2.2]⟩
  obtain ⟨_,⟨j,rfl,active⟩,f,hf,var⟩ := one_ball D d distinct first comm eq fixed ne
    (fun l => (M l).unary d (nz l) ha) (ball k d.O cl)
    (fun j _ => (M _).axis_ball d (nz _) ha triv (norm _) (fix j) cl)
  exact ⟨_,(M _).unit_parameter d (nz _) ha triv (norm _) (fix j) active,
    (M _).stable_fourth d (nz _) ha cl triv half i,f,hf,var⟩

/-- The class function subspace for one unit parameter, in the
coordinates of the given split factor and additive character. -/
def UnitBall (i : SL P →* T) (a : SL P →* GroupSp (Fin 3) P) (ha : ActsOnPair 2 a)
    (d : CharacterData ψ) (cl : IsClopen (d.O : Set P)) (U : Submodule k (T → k)) : Prop :=
  let _ := d.compact
  ∃ u : P, ∃ nu : u ≠ 0, u ∈ d.O ∧ u⁻¹ ∈ d.O ∧ ∃ M : ThreeVariables ψ u,
    U = relations i (M.unary d nu ha) (ball k d.O cl)

theorem from_rank [ContinuousInv₀ P] {E L Q W : Type}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group L] [TopologicalSpace L]
    [AddCommGroup W] [Module k W]
    (d : CharacterData ψ) [IsLocalRing d.O] (cl : IsClopen (d.O : Set P))
    (triv : ∀ r ∈ d.O, ψ r = 1) (half : (2:P)⁻¹ ∈ d.O)
    (nz : ∀ j, c j ≠ 0) (norm : ∀ j y, c j*y^2 ∈ d.O ↔ y ∈ d.O)
    (distinct : ∀ i j, i ≠ j → ∀ a b : P, a ≠ 0 → b ≠ 0 → c i * a^2 ≠ c j * b^2)
    (reps : ∀ b : P, b ≠ 0 → ∃ j s, s ≠ 0 ∧ b = c j * s^2)
    (S : ∀ j, SliceModel ψ 0 1 (c j) E L Q W) (origin : ∀ j, (S j).AtOrigin)
    (M : ∀ l, ThreeVariables ψ (c l))
    (m : ℕ) (mk : (m:k) ≠ 0) (lim : Tendsto (fun n : ℕ => (m:P)^n) atTop (𝓝 0))
    (sm : ∀ v, IsLocallyConstant (fun g => μ g v))
    (inv : ∀ v, (∀ g, μ g v = v) → v = 0)
    (rank : ∀ v X, X.IsSymm → freq d.add μ X v → X.rank ≤ 1)
    (ha : ActsOnPair 2 a) (first : ∀ g, τ (i g) = μ (a g))
    (comm : ∀ t g, Commute (τ t) (μ (extendPair 2 P g)))
    (eq : ∀ g y, res (μ (extendPair 2 P g) y) = ρ g (res y))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (ne : restriction τ res x t ≠ restriction τ res x u)
    (sph : AxisFixed d.O a μ x) :
    ∃ U, UnitBall i a ha d cl U ∧ Admissible (restriction τ res x) U := by
  have low := of_rank_bound d μ m mk lim sm rank
  obtain ⟨D⟩ := low.coordinates inv nz reps (fun j => (M j).ω) (fun j => (M j).scalar)
    (fun j => (S j).stab low (nz j) (origin j))
  obtain ⟨l,unit,good⟩ := from_coordinates d cl triv half nz norm distinct M D ha
    first comm eq fixed ne sph
  exact ⟨_,⟨c l,nz l,by simpa using (norm l 1).mpr d.O.one_mem,unit,M l,rfl⟩,good⟩

end
end ACSP.Balls
