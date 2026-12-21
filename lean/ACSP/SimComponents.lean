import ACSP.SimRestriction
import ACSP.ComponentStages

/-!
# The finite-level comparison for the unitary surface

The geometric input describes the restriction to the component and
the action of rational translations there. Its degree-one classes are
those of the discrete subgroup. Density and passage to smaller levels
give the asserted comparison for the completed group.
-/
namespace ACSP.Picard.Sim
open Levels
noncomputable section
variable {k I V E A Γ : Type} [Field k] [AddCommGroup V] [Module k V]
    [Group E] [TopologicalSpace E] [Group A] [TopologicalSpace A] [Group Γ]
    {t q : ℕ} [Fact t.Prime] {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
    {p : E →* A} {ι : J t I q →* A} {j : Γ →* E}

structure Components (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) (j : Γ →* E)
    (p : E →* A) (ι : J t I q →* A) where
  levels : ComponentLevels (awayLevel ι)
  stages : ComponentStages j p levels k (fixed q ρ)
  stable : ∀ U h, ∀ v ∈ stages.space U, act q ρ h v ∈ stages.space U
  rational : ∀ U h (v : stages.space U), RationalAction j p U.val (ι h) (stages.read U v)
    (stages.read U ⟨act q ρ h v.val,stable U h _ v.property⟩)

variable [IsTopologicalGroup E] [TotallyDisconnectedSpace E] [IsTopologicalGroup A]

def Components.restriction (C : Components ρ j p ι)
    (dense : DenseRange j) (op : IsOpenMap p) (proper : IsProperMap p)
    (onto : Function.Surjective p) : Restriction ρ p ι where
  r := C.stages.project
  onto := C.stages.onto dense op proper onto
  action := by
    intro h g e v x y hy
    obtain ⟨U,hv⟩ := C.stages.cover v
    let z : C.stages.space U := ⟨v,hv⟩
    let w : C.stages.space U := ⟨act q ρ h v,C.stable U h v hv⟩
    have l : (awayLevel ι).comap p ≤ pre p U.val :=
      Subgroup.comap_mono (C.levels.contains U.val U.property)
    change (C.stages.project z.val).val y = (C.stages.project w.val).val x
    rw [C.stages.project_at,C.stages.project_at]
    exact (C.rational U h z).on_completion proper.continuous dense g e
      (Subgroup.inclusion l x) (Subgroup.inclusion l y) hy

end
end ACSP.Picard.Sim
