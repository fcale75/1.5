import ACSP.PrincipalImage

/-! # An exact commutator identity

Take s = (1+d)/2, g = s(1+y)². Conjugation by y sends g to d⁻¹g.
Multiplying the intertwiner by a suitable polynomial in g produces
a principal unit u with the same intertwining property. -/
namespace ACSP.OddDivision
open ClassSet Hermitian IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]

omit [IsUltrametricDist D] in
theorem reverser_identity {d : Dˣ} {y s g u : D} (ny : 2*y ≠ 0)
    (rev : y*d.val = (d⁻¹).val*y) (hs : s = (1+d.val)*(2:D)⁻¹)
    (hg : g = s*(1+y)^2) (hu : (2*y)*u = g-(1+y^2)) :
    g*u = d.val*u*g := by
  have rev' : y*(d⁻¹).val = d.val*y := by
    apply mul_right_cancel₀ d.ne_zero
    rw [mul_assoc,Units.inv_mul,mul_one,mul_assoc,rev,← mul_assoc,Units.mul_inv,one_mul]
  have sqd : Commute (y^2) d.val := by
    rw [Commute,SemiconjBy,sq,mul_assoc,rev,← mul_assoc,rev',mul_assoc]
  have cy : Commute y ((1+y)^2) := ((Commute.one_right y).add_right (Commute.refl y)).pow_right _
  have sc : Commute (1+y^2) g := by
    rw [hg,hs]
    exact (Commute.one_left _).add_left
      ((((Commute.one_right _).add_right sqd).mul_right
        (Commute.ofNat_right _ _).inv_right₀).mul_right (cy.pow_left _))
  have ys : y*s = (d⁻¹).val*(s*y) := by
    rw [hs,← mul_assoc y,mul_add,mul_one,rev,mul_assoc (1+d.val),
      ((Commute.ofNat_right y 2).inv_right₀).eq.symm,← mul_assoc (d⁻¹).val,
      mul_add,mul_one,Units.inv_mul,add_mul,add_mul,one_mul,mul_assoc,add_comm]
  have yg : y*g = (d⁻¹).val*(g*y) := by
    rw [hg,← mul_assoc,ys,mul_assoc,mul_assoc,cy.eq,← mul_assoc s]
  apply mul_left_cancel₀ ny
  have h : (2*y)*g = (d⁻¹).val*(g*(2*y)) := by rw [two_mul,add_mul,yg,mul_add,mul_add]
  have r : (2*y)*d.val = (d⁻¹).val*(2*y) := by rw [two_mul,add_mul,rev,mul_add]
  rw [← mul_assoc,h,mul_assoc,mul_assoc,hu,← mul_assoc (2*y),← mul_assoc (2*y),r,
    mul_assoc,mul_assoc,← mul_assoc (2*y) u,hu,mul_sub,sub_mul,sc.eq]

end
end ACSP.OddDivision
