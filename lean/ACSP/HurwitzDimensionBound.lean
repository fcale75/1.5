import ACSP.HurwitzOneProjection

/-!
# The upper bound for a nontrivial cubic summand

Pass to the quotient by the invariant line. Maps to this quotient
lift from the dual even modules. Their images are therefore controlled
by the two even ranks, without needing to classify arbitrary extensions.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation Weil
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable {W : Type} [AddCommGroup W] [Module k W] (υ : G →* W ≃ₗ[k] W)

variable (α β : G →* Y ≃ₗ[k] Y)

structure EvenData where
  j : V →ₗ[k] Y
  embed : Function.Injective j
  equiv : ∀ g v, α g (j v) = j (τ g v)
  e : G → V
  gen : Generates τ e
  y : Y
  delta : ∀ g, α g y - y = j (e g)

structure Line where
  r : k →ₗ[k] M
  inj : Function.Injective r
  fixed : ∀ g a, ρ g (r a) = r a
  q : M →ₗ[k] P
  ker : q.ker = r.range
  act : ∀ g m, q (ρ g m) = σ g (q m)
  onto : Function.Surjective q

variable (L : Line ρ σ) (D : EvenData τ α) [FiniteDimensional k V]

include L D in
theorem lift_image (f : Dual k V →ₗ[k] P) (hf : Intertwines τ σ f) (ne : f ≠ 0) :
    ∃ v : Dual k Y →ₗ[k] M, Intertwines α ρ v ∧ v ≠ 0 ∧ f.range = v.range.map L.q := by
  obtain ⟨v,hv,_,eq⟩ := lift τ ρ σ L.r L.inj L.fixed L.q L.ker L.act
    α D.j D.embed D.equiv D.e D.gen D.y D.delta L.onto f hf
  rw [LinearMap.range_comp] at eq
  refine ⟨v,hv,?_,eq.symm⟩
  intro h
  apply ne
  rw [← LinearMap.range_eq_bot,← eq,h,LinearMap.range_zero,Submodule.map_bot]

include L D in
theorem unique_quotient (one : UniqueImage α ρ) : UniqueImage τ σ := by
  intro f h hf hh nf nh
  obtain ⟨u,hu,nu,eq⟩ := lift_image τ ρ σ α L D f hf nf
  obtain ⟨v,hv,nv,eq'⟩ := lift_image τ ρ σ α L D h hh nh
  rw [eq,eq',one _ _ hu hv nu nv]

include L D in
theorem excluded_quotient (no : Excluded α ρ) : Excluded τ σ := by
  intro f hf
  by_contra ne
  obtain ⟨u,hu,nu,_⟩ := lift_image τ ρ σ α L D f hf ne
  exact nu (no u hu)

include L in
theorem dimension [FiniteDimensional k M] : finrank k M = finrank k P + 1 := by
  have h := L.q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr L.onto,finrank_top,L.ker,
    LinearMap.finrank_range_of_inj L.inj,finrank_self] at h
  exact h.symm

include L D in
theorem dimension_bound [FiniteDimensional k W] [FiniteDimensional k M] [FiniteDimensional k Y]
    (E : EvenData υ β) (coords : Coordinates τ σ υ Y) (one : UniqueImage α ρ)
    (zero : Excluded β ρ) : finrank k M ≤ finrank k Y + 1 := by
  have : FiniteDimensional k P := Module.Finite.of_surjective L.q L.onto
  rw [dimension ρ σ L]
  exact Nat.add_le_add_right (upper τ σ υ coords (unique_quotient τ ρ σ α L D one)
    (excluded_quotient υ ρ σ β L E zero)) _

end
end ACSP.Hurwitz.FixedLine
