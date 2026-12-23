import ACSP.HurwitzMatchProfile

/-!
# Eight representatives suffice at levels two through four

For a fixed first endpoint at infinity we may translate the other
column into the bounds of the table. The profiles give actual
rotations to the listed examples, allowing a central translation.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem minimize_central (g : Linear) :
    ∃ y : Linear, project y ∈ cusp.range ∧ mat (y*g) 2 0 = mat g 2 0 ∧
      mat (y*g) 1 0 = mat g 1 0 ∧ CentralMinimum (mat (y*g) 0 0) (mat g 2 0) := by
  obtain ⟨u,hu,h⟩ := shortest (entry g 0 0) (entry g 2 0)
    (fun v => v ∈ order ∧ v + star v = 0) ⟨order.zero_mem,by simp⟩ (fun _ e => e.1)
  obtain ⟨y,hy,e⟩ := vertical hu.1 hu.2
  have c : mat (y*g) 2 0 = mat g 2 0 := by rw [mat_mul,e,row_preserved]
  have b : mat (y*g) 1 0 = mat g 1 0 := by
    rw [mat_mul,e]
    simp only [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [T]
  have a : mat (y*g) 0 0 = mat g 0 0 + u * mat g 2 0 := by
    rw [mat_mul,e]
    simp only [Matrix.mul_apply,Fin.sum_univ_succ]
    simp [T]
  refine ⟨y,hy,c,b,?_⟩
  intro v hv pv
  rw [a,add_assoc,← add_mul]
  exact h _ ⟨order.add_mem hu.1 hv,by rw [star_add,add_add_add_comm,hu.2,pv,add_zero]⟩

theorem reduced_profile (g : Linear) (h : 1 < depth g) (k : depth g ≤ 4)
    (b : normSq (mat g 1 0) ≤ depth g / 2) (a : CentralMinimum (mat g 0 0) (mat g 2 0)) :
    ∃ t : Fin 11, ∃ d : Linear, project d • point 1 = point 1 ∧
      project d • point (model t) = point g := by
  have z : mat g 0 0 ≠ 0 := by
    intro e
    have r := depth_right lifts.w (lifts.w⁻¹*g) ((inversion g).trans e)
    rw [mul_inv_cancel_left,show depth lifts.w = 1 by rw [depth,
      show mat lifts.w 2 0 = 1 by rfl,map_one]] at r
    exact (ne_of_gt h) r
  have iso := pairing g 0 0
  rw [show J 0 0 = 0 by rfl] at iso
  obtain ⟨A,B,ha,hb,t,ht,ht',l,hl⟩ :=
    column_listed (entry g 0 0) (entry g 1 0) (entry g 2 0) iso h k z b a
  rw [← ht] at ha
  rw [← ht'] at hb
  exact ⟨t,model_rotation g t l ha z hb hl⟩

theorem edge_reduction (g : Linear) (h : 1 < depth g) (k : depth g ≤ 4) :
    ∃ t : Fin 8, ∃ d : Projective, d • point 1 = point 1 ∧
      d • point (exampleLift t) = point g := by
  obtain ⟨u,hu,cu,bu⟩ := reduce_middle g (by linarith)
  obtain ⟨v,hv,cv,bv,m⟩ := minimize_central (u*g)
  have e : depth (v*(u*g)) = depth g := by rw [depth,depth,cv,cu]
  obtain ⟨t,d,hd,f⟩ := reduced_profile (v*(u*g)) (by rw [e]; exact h)
    (by rw [e]; exact k) (by rw [e,bv]; exact bu) (by rw [cv]; exact m)
  have fix : project (v*u) • point 1 = point 1 := by
    rw [action_point,mul_one,point,point,map_one,stabilizes,map_mul]
    exact cusp.range.mul_mem hv hu
  refine ⟨sampleIndex t,(project (v*u))⁻¹ * (project d * project (turn t)),?_,?_⟩
  · rw [mul_smul,mul_smul,turn_fix,hd]
    exact inv_smul_eq_iff.mpr fix.symm
  rw [mul_smul,mul_smul,action_point,← model,f,inv_smul_eq_iff,action_point,mul_assoc]

theorem spans_eight : Spans examples := by
  intro q h k
  obtain ⟨g,rfl⟩ := point_onto q
  have e := lt_of_le_of_ne (positive_level h) (Ne.symm k)
  have f := h.2
  rw [level_point,inv_one,one_mul] at e f
  obtain ⟨t,d,hd,eq⟩ := edge_reduction g e f
  exact ⟨_,⟨t,rfl⟩,d,hd,eq⟩

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

theorem presentation_of_eight (checks : ∀ t, EdgeCheck (point 1) (point (exampleLift t)))
    (cover : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b := by
  apply presentation_of_cover spans_eight _ cover
  rintro _ ⟨t,rfl⟩
  exact checks t


end
end ACSP.Hurwitz.Arithmetic
