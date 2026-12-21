import ACSP.ExchangeAction
import ACSP.Constituent

/-!
# The scalar coordinates of a rank-one representation

Take a basis of the twisted quotient at the first column, with no
finiteness condition. A Schwartz function has finite image. Hence
each vector uses only finitely many of the scalar coordinate maps.
-/
namespace ACSP.Sp
open Matrix Shear Slices Frequency Filter Topology
open scoped Matrix
noncomputable section

variable {P k V W : Type*} [Field P] [Field k] [TopologicalSpace P]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ψ : P → kˣ} {D : CharacterData ψ} {c : P}
    {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V} {ν : GroupSp (Fin 3) P →* W ≃ₗ[k] W}

theorem finite_coordinates {I T : Type*} [TopologicalSpace T] (b : Module.Basis I k V)
    (f : T → V) (lc : IsLocallyConstant f) (cp : IsCompact (Function.support f)) :
    {i | ∃ u, b.coord i (f u) ≠ 0}.Finite := by
  let K := Function.support f
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp cp
  have fin := (lc.comp_continuous (continuous_subtype_val (p := fun x => x ∈ K))).range_finite
  have small := fin.biUnion (t := fun v => ((b.repr v).support : Set I))
    (fun v _ => (b.repr v).support.finite_toSet)
  apply small.subset
  rintro i ⟨u,hu⟩
  have mem : u ∈ K := fun z => hu (by rw [z,map_zero])
  exact Set.mem_biUnion (show f u ∈ Set.range (f ∘ (Subtype.val : K → T)) from ⟨⟨u,mem⟩,rfl⟩)
    (Finsupp.mem_support_iff.mpr hu)

abbrev Index (D : CharacterData ψ) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (c : P) :=
  ↥(Module.Basis.ofVectorSpaceIndex k (Fiber D.add ρ c))

variable [IsAlgClosed k] [NeZero (2 : P)]

theorem ScalarModel.coordinate (M : ScalarModel ψ c ν) (R : SmallRank D ρ)
    (nc : c ≠ 0) (stab : StabTrivial D.add ρ c)
    (g : V →ₗ[k] Col P → Fiber D.add ρ c)
    (lc : ∀ x, IsLocallyConstant (g x)) (cp : ∀ x, IsCompact (Function.support (g x)))
    (eq : ∀ x u (nu : u ≠ 0), g x u = atPoint D.add ρ c u nu x)
    (l : Fiber D.add ρ c →ₗ[k] k) :
    ∃ p : V →ₗ[k] W, (∀ x u, M.val (p x) u = l (g x u)) ∧
      ∀ a x, p (ρ a x) = ν a (p x) := by
  let F : V →ₗ[k] Col P → k := LinearMap.pi (fun u => l.comp ((LinearMap.proj u).comp g))
  have sm (x : V) : IsLocallyConstant (F x) := (lc x).comp l
  have compact (x : V) : IsCompact (Function.support (F x)) := by
    apply (cp x).of_isClosed_subset ((sm x).isOpen_fiber 0).isClosed_compl
    intro u nz z
    apply nz
    change l (g x u) = 0
    rw [z,map_zero]
  obtain ⟨p,formula⟩ := lift_schwartz M.val M.inj M.onto F sm compact
  have val (x : V) (u : Col P) : M.val (p x) u = l (g x u) := congrFun (formula x) u
  refine ⟨p,val,M.automatic R nc ?_ ?_⟩
  · intro B h x
    apply M.inj
    apply Slices.unique (M.lc _) (M.lc _) D.nz D.lim
    intro u nu
    rw [M.shear,val,val,eq _ _ nu,eq _ _ nu,eval_shear,map_smul,smul_eq_mul]
  · intro A x
    apply M.inj
    apply Slices.unique (M.lc _) (M.lc _) D.nz D.lim
    intro u nu
    rw [M.changeVars,val,val,eq _ _ nu,eq _ _ (moved_ne A nu),eval_levi _ _ _ stab]

variable [IsTopologicalRing P] [ContinuousInv₀ P] [T1Space P]

theorem ScalarModel.expand (M : ScalarModel ψ c ν) (R : SmallRank D ρ)
    (nc : c ≠ 0) (stab : StabTrivial D.add ρ c) :
    ∃ p : Index D ρ c → V →ₗ[k] W,
      (∀ i a x, p i (ρ a x) = ν a (p i x)) ∧
      (∀ x, (Function.support (fun i => p i x)).Finite) ∧
      ∀ x u, u ≠ 0 → freq D.add ρ (point c u) x → ∃ i, p i x ≠ 0 := by
  let _ := D.compact
  obtain ⟨g,lc,cp,eq⟩ := schwartz D.add ρ c D.O D.valuation D.conductor D.nz D.lim
    R.smooth nc stab (uniform_slices D.add ρ c D.O D.valuation D.conductor D.lc D.nt
      D.nz D.lim R.smooth R.per R.low nc stab)
  let b := Module.Basis.ofVectorSpace k (Fiber D.add ρ c)
  choose p ev equiv using fun i => M.coordinate R nc stab g lc cp eq (b.coord i)
  refine ⟨p,equiv,?_,?_⟩
  · intro x
    apply (finite_coordinates b _ (lc x) (cp x)).subset
    intro i hi
    change ∃ u, b.coord i (g x u) ≠ 0
    by_contra! z
    apply hi
    apply M.inj
    ext u
    rw [ev,map_zero]
    exact z u
  · intro x u nu occ
    have nz : g x u ≠ 0 := by rw [eq _ _ nu]; exact (atPoint_ne _ _ _ _ _ _).mpr occ
    by_contra! z
    apply nz
    apply b.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply,← Module.Basis.coord_apply,← ev,z,map_zero]
    rfl

variable {C : Type*} {a : C → P}

omit [ContinuousInv₀ P] [T1Space P] [IsAlgClosed k] in
theorem of_rank_bound (D : CharacterData ψ) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (smooth : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (rank : ∀ x M, M.IsSymm → freq D.add ρ M x → M.rank ≤ 1) : SmallRank D ρ := by
  let _ := D.compact
  let μ := ρ.comp (N (Fin 3) P).subtype
  have lc (x : V) : IsLocallyConstant (fun g => μ g x) :=
    (smooth x).comp_continuous continuous_subtype_val
  refine ⟨smooth,periods_of_smooth μ t tk (shrink lim) lc,?_⟩
  intro χ x occ
  obtain ⟨M,sym,rfl⟩ := all_characters D.add D.O D.lc D.nt D.conductor D.nz D.lim χ
    (smooth_of_occurs μ occ (lc x))
  exact ⟨M,sym,rank x M sym occ,rfl⟩

omit [ContinuousInv₀ P] [T1Space P] [NeZero (2 : P)] in
theorem SmallRank.detect (R : SmallRank D ρ)
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (x : V) (nz : x ≠ 0) :
    ∃ j u, u ≠ 0 ∧ freq D.add ρ (point (a j) u) x := by
  let μ := ρ.comp (N (Fin 3) P).subtype
  have no (v : V) (hv : ∀ h, μ h v = v) : v = 0 :=
    fixed v (fixed_by_shears ρ D.nz D.lim v (R.smooth v) (fun B h => hv (n B h)))
  exact nonzero_frequency μ (pairing D.add) D.add (onto D.add)
    (fun g h => (commute g h).map μ) R.per R.low no a reps x nz

theorem SmallRank.coordinates [Finite C] (R : SmallRank D ρ)
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (nz : ∀ j, a j ≠ 0) (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (ω : C → GroupSp (Fin 3) P →* W ≃ₗ[k] W)
    (M : ∀ j, ScalarModel ψ (a j) (ω j))
    (stab : ∀ j, StabTrivial D.add ρ (a j)) :
    Nonempty (Weil.Coordinates (Σ j, Index D ρ (a j)) ρ ω) := by
  choose p eq fin det using fun j => (M j).expand R (nz j) (stab j)
  refine ⟨⟨Sigma.fst,fun i => p i.1 i.2,fun i => eq i.1 i.2,?_,?_⟩⟩
  · intro x
    apply (Set.finite_univ.sigma (fun j _ => fin j x)).subset
    exact fun i hi => ⟨Set.mem_univ _,hi⟩
  · intro x hx
    obtain ⟨j,u,nu,h⟩ := R.detect fixed reps x hx
    obtain ⟨i,hi⟩ := det j x u nu h
    exact ⟨⟨j,i⟩,hi⟩

variable {E L Q Y : Type*} [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [IsTopologicalGroup E] [AddCommGroup Y] [Module k Y]

omit [ContinuousInv₀ P] in
theorem SmallRank.characteristic (R : SmallRank D ρ)
    (ℓ : ℕ) [CharP k ℓ] (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (nz : ∀ j, a j ≠ 0) (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (S : ∀ j, SliceModel ψ 0 1 (a j) E L Q Y) (x : V) (nx : x ≠ 0) : ℓ = 2 := by
  obtain ⟨j,u,nu,occ⟩ := R.detect fixed reps x nx
  obtain ⟨v,hv⟩ := axis_frequency D.add ρ nu occ
  apply (S j).characteristic R ℓ (nz j) one_ne_zero (basePoint P) (x := v)
  change freq D.add ρ (point (a j) (first P)) v
  rwa [point_first]

/-- The characteristic and embedding assertions of Lemma 4.7. Only
the slice with first coordinate one is needed for each square class. -/
theorem oscillator [Finite C] (D : CharacterData ψ) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (ℓ : ℕ) [CharP k ℓ] (x : V) (nx : x ≠ 0)
    (t : ℕ) (tk : (t : k) ≠ 0) (lim : Tendsto (fun n : ℕ => (t : P)^n) atTop (𝓝 0))
    (smooth : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (fixed : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (rank : ∀ v M, M.IsSymm → freq D.add ρ M v → M.rank ≤ 1)
    (nz : ∀ j, a j ≠ 0) (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (S : ∀ j, SliceModel ψ 0 1 (a j) E L Q Y)
    (origin : ℓ = 2 → ∀ j, (S j).AtOrigin)
    (ω : C → GroupSp (Fin 3) P →* W ≃ₗ[k] W)
    (M : ℓ = 2 → ∀ j, ScalarModel ψ (a j) (ω j)) :
    ℓ = 2 ∧ Nonempty (Weil.Coordinates (Σ j, Index D ρ (a j)) ρ ω) := by
  have R := of_rank_bound D ρ t tk lim smooth rank
  have two := R.characteristic ℓ fixed nz reps S x nx
  exact ⟨two,R.coordinates fixed nz reps ω (M two) (fun j => (S j).stab R (nz j) (origin two j))⟩

end
end ACSP.Sp
