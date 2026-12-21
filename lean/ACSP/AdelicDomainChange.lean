import ACSP.BettiTowerCohomology

/-! # A single uniformizing domain suffices for all equivariant models -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Topology
noncomputable section
variable {Γ H D E : Type} [Group Γ] [Group H] [TopologicalSpace H]
    [TopologicalSpace D] [MulAction Γ D] [TopologicalSpace E] [MulAction Γ E]
    {ι : Γ →* H} {T : BettiTower H}
attribute [local instance] BettiTower.top

def Uniformizes.reparametrize (u : Uniformizes T ι D) (e : E ≃ₜ D)
    (act : ∀ (g : Γ) x, e (g • x) = g • e x) : Uniformizes T ι E where
  bound := u.bound
  chart K h := (u.chart K h).comp ⟨_,((Homeomorph.refl H).prodCongr e).continuous⟩
  quotient K h := (u.quotient K h).comp ((Homeomorph.refl H).prodCongr e).isQuotientMap
  fibers K h z w := by
    change u.chart K h (z.1,e z.2) = u.chart K h (w.1,e w.2) ↔ _
    rw [u.fibers]
    simp only [← act,e.injective.eq_iff]
  equivariant J K hJ hK a ha x d := u.equivariant J K hJ hK a ha x (e d)

theorem analyticTower_functorial [IsTopologicalGroup H] (ι : Γ →* H) (D : Type)
    [TopologicalSpace D] [MulAction Γ D] : (analyticTower ι D).functorial := by
  constructor
  · intro K a ha mem
    apply ContinuousMap.ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := Quotient.exists_rep (s := adelicRelation ι D K.group) z
    apply Quotient.sound
    exact ⟨1,a,mem,by simp,by simp⟩
  intro J K L a b c ha hb hc eq
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := Quotient.exists_rep (s := adelicRelation ι D L.group) z
  change Quotient.mk (adelicRelation ι D K.group) (x*b*a,y) =
    Quotient.mk (adelicRelation ι D K.group) (x*c,y)
  rw [mul_assoc,eq]

end
end ACSP.Picard.Sim.Ball.DoubleCosets
