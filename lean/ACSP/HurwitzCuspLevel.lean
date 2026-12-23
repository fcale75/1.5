import ACSP.HurwitzFullStabilizer

/-!
# Level on the orbit of infinity

Right multiplication by the stabilizer changes the first column by
a unit on the right. The norm of the bottom left entry consequently
gives a well-defined symmetric function on pairs of cusps.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

abbrev V := Projective ⧸ cusp.range
def o (g : Projective) : V := QuotientGroup.mk g
def point (g : Linear) : V := o (project g)

theorem o_onto : Function.Surjective o := QuotientGroup.mk_surjective

theorem point_onto : Function.Surjective point := o_onto.comp project_onto

theorem same_o (x y : Projective) : o x = o y ↔ x⁻¹*y ∈ cusp.range := QuotientGroup.eq

theorem stabilizes (x : Projective) : o x = o 1 ↔ x ∈ cusp.range := by
  rw [same_o,mul_one,Subgroup.inv_mem_iff]

theorem same_point (x y : Linear) : point x = point y ↔ mat (x⁻¹*y) 2 0 = 0 := by
  rw [point,point,same_o,← map_inv,← map_mul,cusp_iff]

def depth (g : Linear) : ℚ := normSq (mat g 2 0)

theorem depth_inv (g : Linear) : depth g⁻¹ = depth g := by
  have a : mat g⁻¹ 2 0 = star (mat g 2 0) := by
    rw [mat_inv]
    simp only [adj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply]
    simp [J]
  rw [depth,depth,a,normSq_star]

theorem depth_right (g u : Linear) (h : mat u 2 0 = 0) : depth (g*u) = depth g := by
  have e : mat (g*u) 2 0 = mat g 2 0 * mat u 0 0 := by
    rw [mat_mul]
    simp [Matrix.mul_apply,Fin.sum_univ_succ,h,middle_zero (g := u) (r := 0) rfl (.inl h)]
  rw [depth,depth,e,map_mul,(corners h).1,mul_one]

theorem depth_change (x y z : Linear) (h : point y = point z) :
    depth (x⁻¹*y) = depth (x⁻¹*z) := by
  have e := depth_right (x⁻¹*y) (y⁻¹*z) ((same_point y z).mp h)
  rw [mul_assoc,mul_inv_cancel_left] at e
  exact e.symm

theorem depth_symm (x y : Linear) : depth (x⁻¹*y) = depth (y⁻¹*x) := by
  rw [← depth_inv (x⁻¹*y),mul_inv_rev,inv_inv]

def representative (v : V) : Linear := (point_onto v).choose

theorem represents (v : V) : point (representative v) = v := (point_onto v).choose_spec

def level (p q : V) : ℚ := depth ((representative p)⁻¹ * representative q)

theorem level_point (x y : Linear) : level (point x) (point y) = depth (x⁻¹*y) := by
  rw [level,depth_change _ _ _ (represents (point y)),depth_symm,
    depth_change _ _ _ (represents (point x)),depth_symm]

theorem level_symm (p q : V) : level p q = level q p := depth_symm _ _

theorem level_zero (p q : V) : level p q = 0 ↔ p = q := by
  obtain ⟨x,rfl⟩ := point_onto p
  obtain ⟨y,rfl⟩ := point_onto q
  rw [level_point,depth,normSq_eq_zero,same_point]

theorem level_translate (g x y : Linear) :
    level (point (g*x)) (point (g*y)) = level (point x) (point y) := by
  rw [level_point,level_point,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def U (p q : V) : Prop := level p q = 1
def E (p q : V) : Prop := p ≠ q ∧ level p q ≤ 4

theorem E_symm {p q : V} (h : E p q) : E q p :=
  ⟨h.1.symm,by rw [level_symm]; exact h.2⟩


end
end ACSP.Hurwitz.Arithmetic
