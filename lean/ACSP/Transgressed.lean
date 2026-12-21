import ACSP.MetaplecticCocycles
import ACSP.CochainDescent

/-! # The relation between a character and a cocycle -/
namespace ACSP.Kernel
open Topology
attribute [local instance] conjugation
noncomputable section
variable {R E G : Type} [Group R] [Group E] [Group G] [TopologicalSpace E]
    [TopologicalSpace G] {ρ : R →* G} {p : E →* G}

/-- The splitting on E restricts to f on the kernel of p. -/
def Transgressed (p : E →* G) (f : circleCharacters E p.ker) (b : splitCocycles ρ) : Prop :=
  ∃ t : E → Circle, Continuous t ∧ (∀ x y, t x + t y - t (x*y) = b.val (p x,p y)) ∧
    ∀ c : p.ker, t c.val = f.val c

theorem character_of_splitting (p : E →* G) (b : splitCocycles ρ)
    (t : E → Circle) (ct : Continuous t)
    (h : ∀ x y, t x + t y - t (x*y) = b.val (p x,p y)) :
    ∃ f : circleCharacters E p.ker, Transgressed p f b := by
  have right (x : E) (c : p.ker) : t (x*c.val) = t x + t c.val := by
    have a := h x c.val
    rw [MonoidHom.mem_ker.mp c.property,b.property.2.2.1] at a
    exact (sub_eq_zero.mp a).symm
  have left (x : E) (c : p.ker) : t (c.val*x) = t c.val + t x := by
    have a := h c.val x
    rw [MonoidHom.mem_ker.mp c.property,b.property.2.1] at a
    exact (sub_eq_zero.mp a).symm
  refine ⟨⟨fun c => t c.val,fun x y => right x.val y,ct.comp continuous_subtype_val,?_⟩,
    t,ct,h,fun _ => rfl⟩
  intro g x
  have a := left g (g • x)
  change t (g*x.val*g⁻¹*g) = t (g*x.val*g⁻¹) + t g at a
  rw [inv_mul_cancel_right,right,add_comm] at a
  exact add_right_cancel a.symm

variable [IsTopologicalGroup E]

theorem cocycle_of_character (j : R →* E) (eq : ∀ x, p (j x) = ρ x)
    (ct : Continuous p) (op : IsOpenMap p) (onto : Function.Surjective p)
    (L : Subgroup E) (o : IsOpen (L : Set E)) (cp : IsCompact (L : Set E))
    [TotallyDisconnectedSpace E] [CompactSpace p.ker] (f : circleCharacters E p.ker) :
    ∃ b : splitCocycles ρ, Transgressed p f b := by
  obtain ⟨V,ov,zero⟩ := zero_on_intersection L o cp f.val f.property.2.1 f.property.1
  obtain ⟨t,c,one,ht⟩ := character_cochain V p.ker f ov zero
  obtain ⟨b,bc,h⟩ := descend_boundary ct op onto f t c ht
  have left (x : G) : b (1,x) = 0 := by
    obtain ⟨y,rfl⟩ := onto x
    simpa only [map_one,one_mul,one,zero_add,sub_self] using (h 1 y).symm
  have right (x : G) : b (x,1) = 0 := by
    obtain ⟨y,rfl⟩ := onto x
    simpa only [map_one,mul_one,one,add_zero,sub_self] using (h y 1).symm
  have coc (x y z : G) : b (x,y) + b (x*y,z) = b (y,z) + b (x,y*z) := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    obtain ⟨z,rfl⟩ := onto z
    rw [← map_mul,← map_mul,← h,← h,← h,← h,mul_assoc]
    abel
  have split (x y : R) : t (j x) + t (j y) - t (j (x*y)) = b (ρ x,ρ y) := by
    rw [map_mul,h,eq,eq]
  refine ⟨⟨b,bc,left,right,coc,t ∘ j,split⟩,t,c,h,fun a => ?_⟩
  simpa only [one_mul,one,zero_add] using ht 1 a

end
end ACSP.Kernel
