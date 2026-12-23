import ACSP.DiagramCorner

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

variable [Finite G]

theorem chart_finite (o : ι) : (action k G r o).ChartFinite (monomials negative k) := by
  let := Fintype.ofFinite G
  intro i
  let v := fun g : G => Finsupp.single (g,corner i r) (1:k)
  refine ⟨Finset.univ.image v,?_,?_⟩
  · intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    exact single_mem _ _ _ _ (corner_subset _ _ _)
  · intro N stableN sub x hx
    change LinearMap.id (R := k) x ∈ N
    apply test hx
    intro l _ hl
    have h : v l.1 ∈ N := sub _ (Finset.mem_image.mpr ⟨l.1,Finset.mem_univ _,rfl⟩)
    have a := invariant_weights (t := action k G r o) stableN h l.2.val (nonnegative i l hl)
    unfold v at a
    rw [on_single,from_corner] at a
    simpa using N.smul_mem (x l) a

theorem coherent (o : ι) : (action k G r o).Coherent (monomials negative k) :=
  ⟨mono_monomials _,stable o,localizes o,chart_finite o⟩

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness
