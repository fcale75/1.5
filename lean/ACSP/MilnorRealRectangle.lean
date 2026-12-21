import ACSP.MilnorFromLaws
import ACSP.SplitRectangle

/-! # Evaluating real symbols in a neighbourhood of one pair -/
namespace ACSP.Milnor
noncomputable section
open Filter Topology Kernel Kubota QuadraticForms Hecke
variable {K : Type} [Field K] {X : Type} [TopologicalSpace X]

def realBit (σ : K →+* ℝ) : KTwo K →+ ZMod 2 where
  toFun z := bit (realSign σ z)
  map_zero' := bit_zero.mpr (map_zero _)
  map_add' x y := by
    have two (z) : realSign σ z + realSign σ z = 0 := by
      obtain ⟨n,a,b,rfl⟩ := symbol_sum z
      simp only [map_sum,realSign_symbol,← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← angle_mul,cancel_sign,angle_one]
    rw [map_add,bit_add (two x) (two y)]

theorem realBit_symbol (σ : K →+* ℝ) (a b : Kˣ) :
    realBit σ (symbol a b) = (realHilbert σ a b).toAdd := by
  change bit (realSign σ (symbol a b)) = _
  rw [realSign_symbol]
  exact congrArg Multiplicative.toAdd (angle_parity _)

theorem realBit_change (σ : K →+* ℝ) (z : KTwo K) :
    realBit (RingHom.id ℝ) (change σ z) = realBit σ z := by
  obtain ⟨n,a,b,rfl⟩ := symbol_sum z
  simp only [map_sum,change_symbol,realBit_symbol,realHilbert_value]
  rfl

theorem negative_near {x : X} {f : X → ℝˣ} (c : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, ((f y).val < 0 ↔ (f x).val < 0) := by
  have h : ContinuousAt (fun y => (f y).val) x := Units.continuous_val.continuousAt.comp c
  rcases lt_or_gt_of_ne (f x).ne_zero with a|a
  · filter_upwards [h.eventually (gt_mem_nhds a)] with y hy using iff_of_true hy a
  filter_upwards [h.eventually (lt_mem_nhds a)] with y hy using iff_of_false
    (not_lt.mpr (le_of_lt hy)) (not_lt.mpr a.le)

theorem realBit_near {x : X} {f : X → KTwo ℝ} (reg : f ∈ symbolsAt x) :
    ∀ᶠ y in 𝓝 x, realBit (RingHom.id ℝ) (f y) = realBit (RingHom.id ℝ) (f x) := by
  obtain ⟨n,a,b,ha,hb,eq⟩ := reg
  filter_upwards [eq,eventually_all.mpr (fun i => negative_near (ha i)),
    eventually_all.mpr (fun i => negative_near (hb i))] with y e u v
  rw [e,eq.self_of_nhds,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [realBit_symbol,realHilbert_value,RingHom.id_apply,u i,v i]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

theorem Law.split_real (A : Law ℝ G) {g h : G}
    (reg : (fun p : G × G => A.c p.1 p.2) ∈ symbolsAt (g,h)) :
    ∃ f : G → ZMod 2, f 1 = 0 ∧ ∀ x y,
      realBit (RingHom.id ℝ) (A.c x y) = f x + f y - f (x*y) := by
  refine split_constant_rectangle (c := fun p : G × G => realBit (RingHom.id ℝ) (A.c p.1 p.2))
    ?_ ?_ (realBit_near reg)
  · intro x y z
    simp only [← map_add,A.assoc]
  intro x
  rw [A.right,map_zero]

end
end ACSP.Milnor
