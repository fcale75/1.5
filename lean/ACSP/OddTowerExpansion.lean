import ACSP.OddTowerAction

/-!
# The scalar coordinates of a rank-one representation

Take a basis of the twisted quotient at the first column, with no
finiteness condition. A Schwartz function has finite image. Hence
each vector uses only finitely many of the scalar coordinate maps.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency Filter Topology
open scoped Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I] {i₀ : I}
    {P k V W : Type*} [Field P] [Field k] [TopologicalSpace P]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ψ : P → kˣ} {D : CharacterData ψ} {c : P}
    {ρ : GroupSp I P →* V ≃ₗ[k] V} {ν : GroupSp I P →* W ≃ₗ[k] W}

abbrev Index (D : CharacterData ψ) (ρ : GroupSp I P →* V ≃ₗ[k] V) (i₀ : I) (c : P) :=
  ↥(Module.Basis.ofVectorSpaceIndex k (Fiber D.add ρ c i₀))

variable [IsAlgClosed k] [NeZero (2 : P)]

theorem ScalarModel.coordinate (M : ScalarModel ψ c ν) (R : Spectrum D ρ)
    (nc : c ≠ 0) (stab : StabTrivial D.add ρ c i₀)
    (g : V →ₗ[k] (I → P) → Fiber D.add ρ c i₀)
    (lc : ∀ x, IsLocallyConstant (g x)) (cp : ∀ x, IsCompact (Function.support (g x)))
    (eq : ∀ x u (nu : u ≠ 0), g x u = atPoint D.add ρ c i₀ u nu x)
    (l : Fiber D.add ρ c i₀ →ₗ[k] k) :
    ∃ p : V →ₗ[k] W, (∀ x u, M.val (p x) u = l (g x u)) ∧
      ∀ a x, p (ρ a x) = ν a (p x) := by
  let F : V →ₗ[k] (I → P) → k := LinearMap.pi (fun u => l.comp ((LinearMap.proj u).comp g))
  have sm (x : V) : IsLocallyConstant (F x) := (lc x).comp l
  have compact (x : V) : IsCompact (Function.support (F x)) := by
    apply (cp x).of_isClosed_subset ((sm x).isOpen_fiber 0).isClosed_compl
    intro u nz z
    apply nz
    change l (g x u) = 0
    rw [z,map_zero]
  obtain ⟨p,formula⟩ := lift_schwartz M.val M.inj M.onto F sm compact
  have val (x : V) (u : (I → P)) : M.val (p x) u = l (g x u) := congrFun (formula x) u
  refine ⟨p,val,M.automatic R nc ?_ ?_⟩
  · intro B h x
    apply M.inj
    apply unique (M.lc _) (M.lc _) D.nz D.lim
    intro u nu
    rw [M.shear,val,val,eq _ _ nu,eq _ _ nu,eval_shear,map_smul,smul_eq_mul]
  · intro A x
    apply M.inj
    apply unique (M.lc _) (M.lc _) D.nz D.lim
    intro u nu
    rw [M.changeVars,val,val,eq _ _ nu,eq _ _ (moved_ne A nu),eval_levi _ _ _ _ stab]

variable [IsTopologicalRing P] [ContinuousInv₀ P] [T1Space P]

theorem ScalarModel.expand (M : ScalarModel ψ c ν) (R : Spectrum D ρ)
    (nc : c ≠ 0) (stab : StabTrivial D.add ρ c i₀) :
    ∃ p : Index D ρ i₀ c → V →ₗ[k] W,
      (∀ i a x, p i (ρ a x) = ν a (p i x)) ∧
      (∀ x, (Function.support (fun i => p i x)).Finite) ∧
      ∀ x u, u ≠ 0 → frequency D.add ρ (point c u) x → ∃ i, p i x ≠ 0 := by
  let _ := D.compact
  obtain ⟨g,lc,cp,eq⟩ := schwartz D.add ρ c i₀ D.O D.valuation D.conductor D.nz D.lim
    R.smooth nc stab (uniform_slices D.add ρ c i₀ D.O D.valuation D.conductor D.lc D.nt
      D.nz D.lim R.smooth R.per R.low nc stab)
  let b := Module.Basis.ofVectorSpace k (Fiber D.add ρ c i₀)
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
    have nz : g x u ≠ 0 := by rw [eq _ _ nu]; exact (atPoint_ne _ _ _ _ _ _ _).mpr occ
    by_contra! z
    apply nz
    apply b.repr.injective
    ext i
    rw [map_zero,Finsupp.zero_apply,← Module.Basis.coord_apply,← ev,z,map_zero]
    rfl

variable {C : Type*} {a : C → P}

theorem Spectrum.coordinates [Finite C] (R : Spectrum D ρ)
    (fixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (nz : ∀ j, a j ≠ 0) (reps : ∀ b : P, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = a j * t^2)
    (ω : C → GroupSp I P →* W ≃ₗ[k] W)
    (M : ∀ j, ScalarModel ψ (a j) (ω j))
    (stab : ∀ j, StabTrivial D.add ρ (a j) i₀) :
    Nonempty (Weil.Coordinates (Σ j, Index D ρ i₀ (a j)) ρ ω) := by
  choose p eq fin det using fun j => (M j).expand R (nz j) (stab j)
  refine ⟨⟨Sigma.fst,fun i => p i.1 i.2,fun i => eq i.1 i.2,?_,?_⟩⟩
  · intro x
    apply (Set.finite_univ.sigma (fun j _ => fin j x)).subset
    exact fun i hi => ⟨Set.mem_univ _,hi⟩
  · intro x hx
    obtain ⟨j,u,nu,h⟩ := R.detect fixed reps x hx
    obtain ⟨i,hi⟩ := det j x u nu h
    exact ⟨⟨j,i⟩,hi⟩

end
end ACSP.Sp.PlaneTest

