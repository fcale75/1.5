import ACSP.TowerVanishing
import ACSP.BettiInjection

/-!
# Applying generic vanishing to classes from the components

The spectral hypotheses concern the action on ordinary cohomology.
The map from the cocycles is constructed from the quotient coverings.
-/
namespace ACSP.Picard.Sim.Cosets
noncomputable section
variable {I T B k : Type} [Group T] [Group B] [Field k] {t : ℕ} [Fact t.Prime]
    {Γ : Subgroup B} (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I) (K : Subgroup T)
local notation "G" => GroupAt ℚ_[t] I

structure BettiInput (k : Type) [Field k] where
  W : Type
  Z : Type
  [groupW : Group W]
  [topW : TopologicalSpace W]
  [weil : IsTopologicalGroup W]
  [ringZ : CommRing Z]
  N : Subgroup W
  [normal : N.Normal]
  [cp : CompactSpace N]
  [td : TotallyDisconnectedSpace N]
  wild : ∀ H : OpenNormalSubgroup N, ∃ n : ℕ, H.toOpenSubgroup.toSubgroup.index = t^n
  V : Type
  [add : AddCommGroup V]
  [mod : Module k V]
  ρ : G →* V ≃ₗ[k] V
  sm : Smooth ρ
  levels : Free δ r K →
    let _ : MulAction Γ (T ⧸ K) := left δ K
    Ball.BettiLevels (r.comp Γ.subtype) (T ⧸ K) ρ
  hl : TowerVanishing Z ρ N sm

variable {δ r K}

theorem BettiInput.spectral [Finite I] (c : BettiInput δ r K k) (tk : (t:k) ≠ 0) :
    Nonempty (SpectralInput δ r K k) := by
  obtain @⟨W,Z,_,_,_,_,N,_,_,_,wild,V,_,_,ρ,sm,levels,hl⟩ := c
  let _ : MulAction Γ (T ⧸ K) := left δ K
  let M := Ball.tower (r.comp Γ.subtype) (T ⧸ K) k
  refine ⟨{ spectral := ?_ }⟩
  intro free action model
  let J := (levels free).comparison M tk
  have spec := hl.at_levels.pullback (Ball.action_smooth _ _ _ M)
    J.choose J.choose_spec.1 J.choose_spec.2
  intro X _ _ σ smooth f inj eq q
  let C := spec.pullback smooth f inj eq
  let _ : Module Z X := Module.compHom X (C.center.act σ smooth)
  apply (C.at_depth q).tower.no_distinct
  intro i H
  obtain ⟨n,h⟩ := wild H
  rw [Subgroup.index_eq_card] at h
  rw [h,Nat.cast_pow]
  exact pow_ne_zero _ tk

end
end ACSP.Picard.Sim.Cosets
