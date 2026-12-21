import ACSP.FrequencyExact
import ACSP.OrbitSpectrum

/-!
# Detecting a character on smooth vectors

A single linear functional will test two different expressions of
the same orbit function. Its character identity is only needed on
smooth vectors, so it extends to the ambient space by linear algebra.
-/
namespace ACSP.Frequency
open Filter Topology
noncomputable section
variable {G V k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field k] [AddCommGroup V] [Module k V] (ρ : G →* V ≃ₗ[k] V)

omit [IsTopologicalGroup G] in
def smoothPart : Submodule k V where
  carrier := {x | IsLocallyConstant (fun g => ρ g x)}
  zero_mem' := by
    change IsLocallyConstant (fun g => ρ g 0)
    simp only [map_zero]
    exact IsLocallyConstant.const _
  add_mem' := by
    intro x y hx hy
    change IsLocallyConstant (fun g => ρ g (x+y))
    simp only [map_add]
    exact IsLocallyConstant.add hx hy
  smul_mem' := by
    intro c x hx
    change IsLocallyConstant (fun g => ρ g (c • x))
    simp only [map_smul]
    exact IsLocallyConstant.comp hx (c • ·)

theorem smooth_stable : Weil.Stable ρ (smoothPart ρ) := by
  intro g x hx
  change IsLocallyConstant (fun a => ρ a (ρ g x))
  simp_rw [← LinearEquiv.mul_apply,← map_mul]
  exact IsLocallyConstant.comp_continuous hx (continuous_id.mul continuous_const)

theorem test_smooth [IsAlgClosed k] (comm : ∀ a b : G, Commute a b)
    {t : ℕ} (tk : (t:k) ≠ 0)
    (lim : ∀ a : G, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    {x : V} (sm : x ∈ smoothPart ρ) {a : G} (move : ρ a x ≠ x) :
    ∃ (χ : G →* kˣ) (L : V →ₗ[k] k), IsLocallyConstant χ ∧ χ a ≠ 1 ∧ L x ≠ 0 ∧
      ∀ g, ∀ y ∈ smoothPart ρ, L (ρ g y) = (χ g : k) * L y := by
  let μ := Shear.restrict ρ _ (smooth_stable ρ)
  let z : smoothPart ρ := ⟨x,sm⟩
  have lc (y : smoothPart ρ) : IsLocallyConstant (fun g => μ g y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp y.property g] with h eq
    exact Subtype.ext eq
  obtain ⟨χ,occ,ne⟩ := detects_motion μ (fun a b => (comm a b).map μ)
    (periods_of_smooth μ t tk lim lc) z a (fun e => move (congrArg Subtype.val e))
  have cl := smooth_of_occurs μ occ (lc z)
  obtain ⟨f,nz,eq⟩ := (functional μ χ z).mp occ
  obtain ⟨L,hL⟩ := f.exists_extend
  rw [← hL] at nz eq
  exact ⟨χ,L,cl,ne,nz,fun g y hy => eq g ⟨y,hy⟩⟩

end
end ACSP.Frequency
