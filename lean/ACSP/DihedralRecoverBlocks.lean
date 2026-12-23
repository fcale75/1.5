import ACSP.DihedralBlockMap

/-! # Recovering integral blocks continuously from an action over the local field -/
namespace ACSP.Hermitian.Orders.Coordinates
open Topology
noncomputable section
variable {G X Y : Type} [Monoid G] [Monoid X] [Monoid Y]
    (j : X →* Y) (f : G →* Y) (inj : Function.Injective j)
    (into : ∀ g, ∃ x, j x = f g)

def recover (inj : Function.Injective j) (into : ∀ g, ∃ x, j x = f g) : G →* X where
  toFun g := (into g).choose
  map_one' := inj (by rw [(into 1).choose_spec,map_one,map_one])
  map_mul' g h := inj (by rw [(into (g*h)).choose_spec,map_mul,map_mul,
    (into g).choose_spec,(into h).choose_spec])

theorem recover_spec (g : G) : j (recover j f inj into g) = f g :=
  (into g).choose_spec

theorem recover_injective (hf : Function.Injective f) : Function.Injective (recover j f inj into) := by
  intro g h e
  apply hf
  rw [← recover_spec j f inj into g,← recover_spec j f inj into h,e]

theorem recover_continuous [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    (hj : IsEmbedding j) (hf : Continuous f) : Continuous (recover j f inj into) := by
  apply hj.continuous_iff.mpr
  rwa [show j ∘ recover j f inj into = f by exact funext (recover_spec j f inj into)]

end
end ACSP.Hermitian.Orders.Coordinates
