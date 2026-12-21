import ACSP.ContinueSplitting

/-! # Splitting an abstract cocycle known on just one open rectangle

No regularity is imposed outside the rectangle. -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A]
    {c : G × G → A} (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))

include coc in
theorem rectangle_section {g h : G} (e : ∀ᶠ p in 𝓝 (g,h), c p = c (g,h)) :
    ∃ U : Set G, IsOpen U ∧ (1:G) ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, c (g,x) + c (g,y) - c (g,x*y) = c (x,y) := by
  have near (f : G × G → G × G) (ct : Continuous f) (eq : f (1,1) = (g,h)) :
      ∀ᶠ p in 𝓝 ((1:G),1), c (f p) = c (g,h) :=
    (show Tendsto f (𝓝 ((1:G),1)) (𝓝 (g,h)) by rw [← eq]; exact ct.continuousAt).eventually e
  have good : ∀ᶠ p in 𝓝 ((1:G),1),
      c (g,p.1) + c (g,p.2) - c (g,p.1*p.2) = c (p.1,p.2) := by
    filter_upwards [
      near (fun p => (g*p.1*p.2,h)) (by fun_prop) (by simp),
      near (fun p => (g*p.1,p.2*h)) (by fun_prop) (by simp),
      near (fun p => (g*p.2,h)) (by fun_prop) (by simp),
      near (fun p => (g,p.2*h)) (by fun_prop) (by simp)] with p a b d f
    have u := coc (g*p.1) p.2 h
    have v := coc g p.2 h
    rw [a,b,add_left_inj] at u
    rw [d,f,add_left_inj] at v
    have w := coc g p.1 p.2
    rw [u,← v] at w
    exact sub_eq_of_eq_add w
  rw [nhds_prod_eq] at good
  obtain ⟨U,hu,V,hv,sub⟩ := mem_prod_iff.mp good
  obtain ⟨W,hw,op,one⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  exact ⟨W,op,one,fun x hx y hy => sub (show (x,y) ∈ U ×ˢ V from ⟨(hw hx).1,(hw hy).2⟩)⟩

include coc in
theorem split_constant_rectangle [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    (right : ∀ x, c (x,1) = 0) {g h : G} (e : ∀ᶠ p in 𝓝 (g,h), c p = c (g,h)) :
    ∃ f : G → A, f 1 = 0 ∧ ∀ x y, c (x,y) = f x + f y - f (x*y) := by
  obtain ⟨U,op,one,law⟩ := rectangle_section coc e
  let t := fun x => c (g,x)
  let r := fun i x : G => t (i⁻¹*x) - c (i,i⁻¹*x)
  have z : t 1 = 0 := right g
  have zero (x : G) : r x x = 0 := by simp [r,right,z]
  have add (i x y : G) (hx : i⁻¹*x ∈ U) (hy : x⁻¹*y ∈ U) :
      r i y = r i x + r x y := by
    have e : t (i⁻¹*x) + t (x⁻¹*y) - t (i⁻¹*x*(x⁻¹*y)) = c (i⁻¹*x,x⁻¹*y) := law _ hx _ hy
    have d := coc i (i⁻¹*x) (x⁻¹*y)
    rw [mul_assoc, mul_inv_cancel_left] at e
    rw [mul_inv_cancel_left,mul_assoc,mul_inv_cancel_left,← e] at d
    unfold r
    rw [eq_sub_of_add_eq' d.symm]
    abel
  obtain ⟨f,hf,loc⟩ := transport_exists op one zero add
  refine ⟨f,hf,fun x y => ?_⟩
  let d := fun u => f (x*u) - f u + c (x,u)
  have lc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    have ct : ContinuousAt (fun y => x*y) u := (continuous_const.mul continuous_id).continuousAt
    filter_upwards [loc u,ct.eventually (loc (x*u))] with v a b
    have h := coc x u (u⁻¹*v)
    rw [mul_inv_cancel_left] at h
    unfold d
    rw [a,b]
    unfold r
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,eq_sub_of_add_eq' h.symm]
    abel
  have e := lc.apply_eq_of_preconnectedSpace y 1
  unfold d at e
  rw [right,hf,mul_one,sub_zero,add_zero] at e
  rw [← e]
  abel

end
end ACSP.Kernel

