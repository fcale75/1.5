import ACSP.HurwitzUnitEdges
import Mathlib.Topology.Homotopy.Lifting

/-!
# Flat labels on the intersection graph of an open cover

Glue copies of each open set indexed by a discrete group P.
A label on an overlap changes the index by right multiplication.
The triangle rule gives compatibility on triple intersections.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section

variable {V X P : Type} [Group P] [TopologicalSpace X] {E : V → V → Prop}

structure OpenCover (E : V → V → Prop) (X : Type) [TopologicalSpace X] where
  patch : V → Set X
  isOpen : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  connected : ∀ i, IsConnected (patch i)
  edges : ∀ i j, E i j ↔ i ≠ j ∧ (patch i ∩ patch j).Nonempty

namespace OpenCover
variable (C : OpenCover E X) {f : V → V → P}

def transition (f : V → V → P) (i j : V) : P := by
  classical
  exact if i = j then 1 else f i j

theorem different {i j : V} (e : i ≠ j) : transition f i j = f i j := by
  rw [transition,ite_eq_right e]

theorem same (i : V) : transition f i i = 1 := by simp [transition]

theorem cocycle (h : Flat E f) (i j k : V) (x : X)
    (hx : x ∈ C.patch i ∩ C.patch j ∩ C.patch k) :
    transition f i j * transition f j k = transition f i k := by
  by_cases a : i = j
  · rw [a,same,one_mul]
  by_cases b : j = k
  · rw [b,same,mul_one]
  have ij := (C.edges i j).mpr ⟨a,x,hx.1⟩
  rw [different a,different b]
  by_cases c : i = k
  · subst k
    rw [same,h.rev i j ij,mul_inv_cancel]
  rw [different c]
  exact h.tri i j k ij ((C.edges j k).mpr ⟨b,x,hx.1.2,hx.2⟩)
    ((C.edges i k).mpr ⟨c,x,hx.1.1,hx.2⟩)

variable [TopologicalSpace P] [DiscreteTopology P]

def bundle (h : Flat E f) : FiberBundleCore V X P where
  baseSet := C.patch
  isOpen_baseSet := C.isOpen
  indexAt x := (C.covers x).choose
  mem_baseSet_at x := (C.covers x).choose_spec
  coordChange i j _ a := a * transition f i j
  coordChange_self i _ _ a := by rw [same,mul_one]
  continuousOn_coordChange i j :=
    ((continuous_of_discreteTopology (f := fun a : P => a * transition f i j)).comp
      (continuous_snd (X := X))).continuousOn
  coordChange_comp i j k x hx a := by rw [mul_assoc,C.cocycle h i j k x hx]

end OpenCover
end
end ACSP.Hurwitz.Complex
