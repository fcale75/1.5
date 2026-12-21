import ACSP.BorelContinuity

/-!
# A continuous representative of a Borel cocycle with values of order two

Use a splitting on an open subgroup V to change the cocycle so that
it vanishes on G × V. For fixed y, the new value at (x,y) is a Borel
character in x on V ∩ yVy⁻¹. This gives local constancy in both variables.
-/
namespace ACSP.Kernel
open Topology Filter Set
noncomputable section
variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (V : Subgroup G) (op : IsOpen (V : Set G)) (c : G × G → Circle) (m : Measurable c)
    (two : ∀ z, c z + c z = 0)
    (coc : ∀ x y z, c (x,y) + c (x*y,z) = c (y,z) + c (x,y*z))

include op m two coc in
theorem extend_cosets (left : ∀ y, c (1,y) = 0) (t : G → Circle) (mt : Measurable t) (tt : ∀ x, t x + t x = 0)
    (split : ∀ x ∈ V, ∀ y ∈ V, t x + t y - t (x*y) = c (x,y)) :
    ∃ u : G → Circle, Measurable u ∧ (∀ x, u x + u x = 0) ∧
      ∀ x y, y ∈ V → u x + u y - u (x*y) = c (x,y) := by
  let r := fun x : G => (QuotientGroup.mk (s := V) x).out
  have same (x y : G) (hy : y ∈ V) : r (x*y) = r x :=
    congrArg Quotient.out (QuotientGroup.mk_mul_of_mem x hy)
  have lc : IsLocallyConstant r := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have o : IsOpen {y | x⁻¹*y ∈ V} := op.preimage (continuous_const.mul continuous_id)
    filter_upwards [o.mem_nhds (show x⁻¹*x ∈ V by simp)] with y hy
    simpa only [mul_inv_cancel_left] using same x (x⁻¹*y) hy
  let v := fun x => (r x)⁻¹*x
  have hv (x : G) : v x ∈ V := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  have cv : Continuous v := lc.continuous.inv.mul continuous_id
  let s := fun x => t (v x) - c (r x,v x)
  have ms : Measurable s := (mt.comp cv.measurable).sub
    (m.comp (lc.continuous.prodMk cv).measurable)
  have hh (x : G) : s x + s x = 0 := by
    unfold s
    rw [sub_add_sub_comm,tt,two,sub_zero]
  have eq (x y : G) (hy : y ∈ V) : s (x*y) = s x + t y - c (x,y) := by
    have a : v (x*y) = v x*y := by unfold v; rw [same x y hy,mul_assoc]
    have b : r x*v x = x := mul_inv_cancel_left _ _
    have e := coc (r x) (v x) y
    rw [b,← split (v x) (hv x) y hy] at e
    unfold s
    rw [same x y hy,a]
    apply sub_eq_zero.mp
    exact (show _ = (c (r x,v x) + c (x,y)) -
      (t (v x) + t y - t (v x*y) + c (r x,v x*y)) by abel).trans (sub_eq_zero.mpr e)
  refine ⟨fun x => s x - s 1,ms.sub measurable_const,fun x => ?_,fun x y hy => ?_⟩
  · dsimp only
    rw [sub_add_sub_comm,hh,hh,sub_zero]
  have h := eq 1 y hy
  rw [one_mul,left,sub_zero] at h
  dsimp only
  rw [eq x y hy,h]
  abel

variable [BaireSpace G]

omit [SecondCountableTopology G] in
include op m two coc in
theorem continuous_on_cosets (zero : ∀ x y, y ∈ V → c (x,y) = 0) : Continuous c := by
  have right (x y v : G) (hv : v ∈ V) : c (x,y*v) = c (x,y) := by
    simpa only [zero _ _ hv,zero_add,add_zero] using (coc x y v).symm
  let W := fun y : G => (V : Set G) ∩ {v | y⁻¹*v*y ∈ V}
  have o (y : G) : IsOpen (W y) := op.inter
    (op.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have one (y : G) : (1:G) ∈ W y := ⟨V.one_mem,by simp⟩
  have eq (x y v : G) (hv : v ∈ W y) : c (x*v,y) = c (v,y) + c (x,y) := by
    have e := coc x v y
    have r := right x y (y⁻¹*v*y) hv.2
    rw [← mul_assoc y,mul_inv_cancel_left] at r
    rwa [zero _ _ hv.1,zero_add,r] at e
  have small (y : G) : ∀ᶠ v in 𝓝 (1 : G), c (v,y) = 0 := by
    obtain ⟨a,U,u,n,s,g⟩ := constant_open (fun x => c (x,y))
      (m.comp (measurable_id.prodMk measurable_const)) (fun x => two (x,y)) (o y) ⟨1,one y⟩
    filter_upwards [overlap u n g] with v hv
    obtain ⟨w,hw,_,h,k⟩ := hv
    rw [eq _ _ _ (s hw),h] at k
    exact add_left_cancel (k.trans (add_zero a).symm)
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x,y⟩
  have t : Tendsto (fun z : G × G => x⁻¹*z.1) (𝓝 (x,y)) (𝓝 1) := by
    simpa using (show Continuous (fun z : G × G => x⁻¹*z.1) from
      continuous_const.mul continuous_fst).tendsto (x,y)
  have l : Tendsto (fun z : G × G => y⁻¹*z.2) (𝓝 (x,y)) (𝓝 1) := by
    simpa using (show Continuous (fun z : G × G => y⁻¹*z.2) from
      continuous_const.mul continuous_snd).tendsto (x,y)
  filter_upwards [t ((o y).mem_nhds (one y)),t.eventually (small y),
    l (op.mem_nhds V.one_mem)] with z hz h k
  have e := eq x y (x⁻¹*z.1) hz
  have r := right z.1 y (y⁻¹*z.2) k
  change c (x⁻¹*z.1,y) = 0 at h
  rw [mul_inv_cancel_left,h,zero_add] at e
  rw [mul_inv_cancel_left] at r
  exact r.trans e

end
end ACSP.Kernel
