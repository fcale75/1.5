import ACSP.HurwitzFourierAxes
import ACSP.HurwitzSummandBound

/-!
# The upper bound at level three

A coordinate seeing the unique simple submodule is injective.
The three signs prevent it from being surjective. This saves one
dimension on each of the two nontrivial cubic summands.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation Weil
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable {W : Type} [AddCommGroup W] [Module k W] (υ : G →* W ≃ₗ[k] W)

variable [CharP k 2] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k M] [FiniteDimensional k Y] [Nontrivial Y]
    (L : Line ρ σ) (w : Fin 3 → G)
    (bar : ρ ((w 0)^2 * (w 1)^2 * (w 2)^2) = 1)
    (coords : Coordinates τ σ υ Y)
    (axes : ∀ x : P, x ≠ 0 → ∃ (α : G →* Y ≃ₗ[k] Y) (p : P →ₗ[k] Y),
      (∀ g v, p (σ g v) = α g (p v)) ∧ p x ≠ 0 ∧
      (Nonempty (Axes τ α w) ∨ Nonempty (Axes υ α w)))

include L bar coords axes in
theorem three_bound (one : UniqueImage τ σ) (no : Excluded υ σ)
    (a : Excluded τ ρ) (b : Excluded υ ρ) : finrank k M ≤ finrank k Y := by
  have : FiniteDimensional k P := Module.Finite.of_surjective L.q L.onto
  rw [dimension ρ σ L]
  have le := upper τ σ υ coords one no
  by_contra! bad
  have eq : finrank k P = finrank k Y := by omega
  have : Nontrivial P := finrank_pos_iff.mp (eq.symm ▸ finrank_pos (R := k) (M := Y))
  have src (T : Submodule k P) (st : Stable σ T) (nz : T ≠ ⊥) :=
    (contains τ σ υ coords T st nz).resolve_right (absent υ σ no _)
  obtain ⟨u,hu,nu,_⟩ := src ⊤ (fun _ _ _ => trivial) top_ne_bot
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show u.range ≠ ⊥ from mt LinearMap.range_eq_bot.mp nu)
  obtain ⟨α,p,act,ne,test⟩ := axes x nx
  have inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot]
    by_contra nz
    have st : Stable σ p.ker := by
      intro g v hv
      rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hv,map_zero]
    obtain ⟨v,hv,nv,sub⟩ := src _ st nz
    rw [one _ _ hu hv nu nv] at hx
    exact ne (LinearMap.mem_ker.mp (sub hx))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  rcases test with D|D
  · exact not_surjective τ ρ σ L w bar α D.some a p act inj sur
  exact not_surjective υ ρ σ L w bar α D.some b p act inj sur

end
end ACSP.Hurwitz.FixedLine
