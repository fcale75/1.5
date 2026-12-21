import ACSP.AlbertAxes

/-! # The right nucleus of an anisotropic octonion algebra consists of scalars -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O] [FiniteDimensional F O]
    {M : Composition F O} (dim : finrank F O = 8) (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0)

include dim ani in
theorem right_nucleus (c : O) (assoc : ∀ x y, (x * y) * c = x * (y * c)) :
    c = M.re c • (1 : O) := by
  let u := M.pure c
  suffices u = 0 from sub_eq_zero.mp this
  by_contra nu
  have a (x y) : (x * y) * u = x * (y * u) := by
    simp only [u,pure,mul_sub,mul_smul_comm,mul_one,assoc]
  have pu : star u = -u := M.pure_star c
  obtain ⟨x,nx,px,xu,_⟩ := M.perpendicular dim u 0 0
  have k : star (x*u) = -(x*u) := by
    rw [star_mul,pu,px,neg_mul_neg,xu pu,neg_neg]
  obtain ⟨y,ny,py,yx,yu,yk⟩ := M.perpendicular dim x u (x*u)
  have q : (x*u)*y + (x*y)*u = 0 := by
    have h := M.right x (u+y)
    simp only [mul_add,add_mul,M.right x u,M.right x y,yu pu,mul_neg] at h
    rw [← sub_eq_zero] at h
    convert h using 1
    abel
  have r : -((x*u)*y) = -((x*y)*u) := by rw [← yk k,← a,yx px,neg_mul]
  rw [neg_inj.mp r,← two_smul F] at q
  have z := smul_right_injective O (two_ne_zero : (2:F) ≠ 0)
    (show (2:F) • ((x*y)*u) = (2:F) • (0:O) by rw [q,smul_zero])
  have nz := mul_ne_zero (mul_ne_zero (ani x nx) (ani y ny)) (ani u nu)
  rw [← M.norm_mul,← M.norm_mul,z] at nz
  apply nz
  apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
  dsimp only
  rw [← M.norm_eq,zero_mul,zero_smul]

end
end ACSP.Cayley.Composition
