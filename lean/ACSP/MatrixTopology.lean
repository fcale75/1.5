import ACSP.ExtendIsometry
import ACSP.Directions

/-!
# Pointwise convergence on rational and completed vectors

A completed column is obtained by extending one rational column.
Conversely the values on rational vectors can be read off in every
completion. This proves equality of the two induced topologies.
-/
namespace ACSP.Hermitian
open Module Topology

variable {I S D : Type*} [Fintype I] [DivisionRing D] [StarRing D]
    [TopologicalSpace D] {A : S → Type*} [∀ s, Ring (A s)] [∀ s, TopologicalSpace (A s)]
    [∀ s, IsTopologicalRing (A s)] {H : Form D (I → D)}
    {f : D →+* ∀ s, A s}

def atPlace (f : D →+* ∀ s, A s) (s : S) := (Pi.evalRingHom A s).comp f

theorem extended_continuous (h : Continuous f) [TopologicalSpace H.group]
    (ct : Continuous H.matrix) (s : S) :
    Continuous (fun g : H.group =>
      (extendLinear (atPlace f s) g.val.toLinearMap : (I → A s) → I → A s)) := by
  apply continuous_pi
  intro x
  have eq (g : H.group) :
      extendLinear (atPlace f s) g.val.toLinearMap x =
        ∑ i, x i • (atPlace f s ∘ H.matrix g (Pi.basisFun D I i)) := by
    conv_lhs => rw [← basis_expand x]
    rw [map_sum]
    simp only [map_smul,extend_basis]
    rfl
  simp_rw [eq]
  apply continuous_finsetSum
  intro i _
  apply (continuous_const (y := x i)).smul
  apply continuous_pi
  intro j
  exact (continuous_apply s).comp (h.comp ((continuous_apply_apply (Pi.basisFun D I i) j).comp ct))

variable {L : Type*} [TopologicalSpace L] (ρ : H.group → L)
    (U : L → ∀ s, (I → A s) → I → A s)

theorem matrix_topology (h : IsInducing f) (ind : IsInducing U)
    (ext : ∀ (g : H.group) s, U (ρ g) s = extendLinear (atPlace f s) g.val.toLinearMap) :
    TopologicalSpace.induced H.matrix inferInstance = TopologicalSpace.induced ρ inferInstance := by
  apply le_antisymm
  · let _ : TopologicalSpace H.group := TopologicalSpace.induced H.matrix inferInstance
    apply continuous_iff_le_induced.mp
    apply ind.continuous_iff.mpr
    apply continuous_pi
    intro s
    simp only [Function.comp_apply,ext]
    exact extended_continuous h.continuous continuous_induced_dom s
  let _ : TopologicalSpace H.group := TopologicalSpace.induced ρ inferInstance
  have ct : Continuous (U ∘ ρ) := ind.continuous.comp continuous_induced_dom
  apply continuous_iff_le_induced.mp
  apply continuous_pi
  intro x
  apply continuous_pi
  intro i
  apply h.continuous_iff.mpr
  apply continuous_pi
  intro s
  have c := (continuous_apply_apply (atPlace f s ∘ x) i).comp ((continuous_apply s).comp ct)
  change Continuous (fun g : H.group => U (ρ g) s (atPlace f s ∘ x) i) at c
  simp only [ext,extend_point] at c
  exact c

end ACSP.Hermitian
