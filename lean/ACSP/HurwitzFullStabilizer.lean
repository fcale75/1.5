import ACSP.HurwitzColumnReduction
import ACSP.HurwitzCuspFrames

/-!
# The full stabilizers of infinity and of the standard oriented edge
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Words.Thirteen

theorem cusp_iff (g : Linear) : project g ∈ cusp.range ↔ mat g 2 0 = 0 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,b,c,d,u,v,w,l,hl,rfl⟩ := cusp_form x
    obtain ⟨s,y,hy,ey⟩ := translation_word a b c d u v w
    obtain ⟨z,hz,p,q,ez⟩ := diagonal_rotation l hl
    rw [map_mul,← hy,← hz,← map_mul,project_eq,mat_mul,ey,ez] at hx
    rcases hx with e | e <;> simp [e,row_preserved,D]
  intro h
  have n := (corners h).1
  rw [(corners h).2] at n
  obtain ⟨y,hy,k,bottom⟩ := reduce_column g 2 rfl n
  obtain ⟨x,_,e⟩ := rotation_of_corners ((bottom 0).trans h) k
  exact (cusp.range.mul_mem_cancel_left hy).mp ⟨x,by rw [e,map_mul]⟩

theorem swap_corners (g : Linear) :
    mat (lifts.w⁻¹*g*lifts.w) 2 0 = mat g 0 2 := by
  rw [mat_mul,mat_mul,mat_inv,show mat lifts.w = I₀ by rfl,
    show adj I₀ = I₀ by decide +kernel]
  simp only [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [I₀]

theorem rotations_in (S : Subgroup Projective)
    (hi : generators.i ∈ S) (hr : generators.r ∈ S)
    (hu : generators.u ∈ S) (hc : generators.c ∈ S) :
    Subgroup.closure rotationsSet ≤ S.comap cusp := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  change cusp x ∈ S
  simp only [rotationsSet,R,C,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl)
  · rw [cusp,show vertex.i = PresentedGroup.of 0 from rfl,cusp_gen]; exact hi
  · rw [cusp,show vertex.r = PresentedGroup.of 1 from rfl,cusp_gen]; exact hr
  · rw [cusp,show vertex.u = PresentedGroup.of 2 from rfl,cusp_gen]; exact hu
  · rw [cusp,show vertex.c = PresentedGroup.of 3 from rfl,cusp_gen]; exact hc

theorem project_onto : Function.Surjective project := QuotientGroup.mk'_surjective signs

theorem edge_stabilizer (g : Projective) (h : g ∈ cusp.range)
    (k : generators.w⁻¹ * g * generators.w ∈ cusp.range)
    (S : Subgroup Projective) (hi : generators.i ∈ S) (hr : generators.r ∈ S)
    (hu : generators.u ∈ S) (hc : generators.c ∈ S) : g ∈ S := by
  obtain ⟨y,rfl⟩ := project_onto g
  rw [show generators.w = project lifts.w by rfl,← map_inv,← map_mul,← map_mul,
    cusp_iff,swap_corners] at k
  obtain ⟨x,hx,ex⟩ := rotation_of_corners ((cusp_iff y).mp h) k
  rw [← ex]
  exact rotations_in S hi hr hu hc hx


end
end ACSP.Hurwitz.Arithmetic
