import ACSP.ContinueSplitting
import ACSP.DoubleClass
import ACSP.FactorCocycle

/-! # Representatives of order two and their restrictions to connected groups -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {R : Type} [Group R]

theorem double_representative [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ρ : R →* G} (z : BorelKernel ρ) (killed : z + z = 0) :
    ∃ b : borelCocycles ρ, (↑b : BorelKernel ρ) = z ∧ ∀ p, b.val p + b.val p = 0 := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  rw [← map_add] at killed
  obtain ⟨u,mu,e⟩ := (QuotientAddGroup.eq_zero_iff (N := borelBoundaries ρ) (b+b)).mp killed
  have eq (x y : G) : b.val (x,y) + b.val (x,y) = u x + u y - u (x*y) := e x y
  obtain ⟨m,l,r,coc,t,ht⟩ := b.property
  obtain ⟨a,ma,h,az⟩ := borel_half
  let f := a ∘ u
  have mf := ma.comp mu
  have one : u 1 = 0 := by simpa [l] using (eq 1 1).symm
  have f1 : f 1 = 0 := by simp [f,one,az]
  have twice (x : G) : f x + f x = u x := h _
  have split (x y : R) : (t x - f (ρ x)) + (t y - f (ρ y)) - (t (x*y) - f (ρ (x*y))) =
      adjust b.val f (ρ x,ρ y) := by
    simp only [adjust,map_mul,← ht]
    abel
  let d : borelCocycles ρ := ⟨adjust b.val f,adjust_measurable m mf,by simp [adjust,l,f1],
    by simp [adjust,r,f1],adjust_cocycle coc f,fun x => t x - f (ρ x),split⟩
  refine ⟨d,Eq.symm ?_,?_⟩
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨f,mf,fun x y => ?_⟩
    change b.val (x,y) - (b.val (x,y) - _) = _
    rw [sub_sub_cancel]
  rintro ⟨x,y⟩
  change adjust b.val f (x,y) + adjust b.val f (x,y) = 0
  unfold adjust
  rw [sub_add_sub_comm,eq,sub_add_sub_comm,add_add_add_comm,twice,twice,twice,sub_self]

variable [MeasurableSpace G] [BorelSpace G] [BaireSpace G]

theorem connected_sign [ConnectedSpace G] {d : G → Circle} (m : Measurable d)
    (add : ∀ x y, d (x*y) = d x + d y) (two : ∀ x, d x + d x = 0) (x : G) : d x = 0 := by
  have ct : Continuous d := cochain_continuous m (continuous_const (y := (0:Circle)))
    (fun x y => sub_eq_zero.mpr (add x y).symm)
  have lc := locally_constant_sign ct two
  rw [lc.apply_eq_of_preconnectedSpace x 1]
  simpa [two] using add 1 1

end
end ACSP.Kernel
