import ACSP.CharacterCochain

/-!
# Descent of the coboundary to the adelic group

Translation by an element of the kernel adds the same value on the
left and on the right. Consequently the coboundary is constant on
each fiber of the product projection.
-/
namespace ACSP.Kernel
open Topology
attribute [local instance] conjugation
noncomputable section
variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G]

theorem descend_circle {p : E → G} (q : IsQuotientMap p) (t : E → Circle) (ct : Continuous t)
    (fixed : ∀ x y, p x = p y → t x = t y) :
    ∃ u : G → Circle, Continuous u ∧ ∀ x, u (p x) = t x := by
  choose s h using q.surjective
  have e : (t ∘ s) ∘ p = t := funext fun x => fixed _ _ (h (p x))
  exact ⟨t ∘ s,q.continuous_iff.mpr (by rw [e]; exact ct),congrFun e⟩

variable [Group E] [Group G] [IsTopologicalGroup E] {p : E →* G}

omit [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalGroup E] in
theorem same_image {x y : E} (h : p x = p y) : ∃ c : p.ker, y = x*c.val :=
  ⟨⟨x⁻¹*y,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]⟩,
    (mul_inv_cancel_left _ _).symm⟩

theorem descend_boundary (ct : Continuous p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (f : circleCharacters E p.ker)
    (t : E → Circle) (c : Continuous t)
    (ht : ∀ (x : E) (a : p.ker), t (x*a.val) = t x + f.val a) :
    ∃ b : G × G → Circle, Continuous b ∧ ∀ x y, t x + t y - t (x*y) = b (p x,p y) := by
  let d := fun x : E × E => t x.1 + t x.2 - t (x.1*x.2)
  have cd : Continuous d := ((c.comp continuous_fst).add
    (c.comp continuous_snd)).sub (c.comp continuous_mul)
  have fixed (x y : E × E) (e : Prod.map p p x = Prod.map p p y) : d x = d y := by
    obtain ⟨a,ha⟩ := same_image (p := p) (x := x.1) (y := y.1) (congrArg Prod.fst e)
    obtain ⟨b,hb⟩ := same_image (p := p) (x := x.2) (y := y.2) (congrArg Prod.snd e)
    have left (w z : E) : t (w*a.val*z) = t (w*z) + f.val a := by
      have eq : w*a.val*z = w*z*(z⁻¹ • a : p.ker).val := by
        change w*a.val*z = w*z*(z⁻¹*a.val*(z⁻¹)⁻¹)
        group
      rw [eq,ht,f.property.2.2]
    unfold d
    rw [ha,hb,← mul_assoc _ x.2,ht,ht,ht,left]
    abel
  obtain ⟨b,bc,hb⟩ := descend_circle ((op.prodMap op).isQuotientMap
    (ct.prodMap ct) (onto.prodMap onto)) d cd fixed
  exact ⟨b,bc,fun x y => (hb (x,y)).symm⟩

end
end ACSP.Kernel
