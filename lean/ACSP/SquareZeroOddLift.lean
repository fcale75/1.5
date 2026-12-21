import ACSP.SquareZeroKernel

/-! # Unique lifting for odd multiplication given any initial lift -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
local notation "S" => Spec (CommRingCat.of k)
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]


variable [CharP k 2] [IsCommMonObj G] {n : ℕ}
local notation "q" => change (Ideal.Quotient.mkₐ k I)

theorem same_double (sq : I^2 = ⊥) (x y : base k A ⟶ G) (h : q ≫ x = q ≫ y) :
    x^2 = y^2 := by
  have e : q ≫ (x * y⁻¹) = 1 := by rw [comp_mul,GrpObj.comp_inv,h,mul_inv_cancel]
  have eq := kernel_two I sq _ e
  rw [mul_pow,inv_pow,mul_inv_eq_one] at eq
  exact eq

theorem odd_on_kernel (sq : I^2 = ⊥) (odd : Odd n) (x : base k A ⟶ G)
    (hx : q ≫ x = 1) : x^n = x := by
  obtain ⟨m,rfl⟩ := odd
  rw [pow_succ,pow_mul,kernel_two I sq x hx,one_pow,_root_.one_mul]

theorem odd_lift_unique (sq : I^2 = ⊥) (odd : Odd n) (x y : base k A ⟶ G)
    (h : q ≫ x = q ≫ y) (pow : x^n = y^n) : x = y := by
  have e : q ≫ (x * y⁻¹) = 1 := by rw [comp_mul,GrpObj.comp_inv,h,mul_inv_cancel]
  apply mul_inv_eq_one.mp
  rw [← odd_on_kernel I sq odd _ e,mul_pow,inv_pow,pow,mul_inv_cancel]

/-- Given a lift x of a, multiply x by the error y / x^n.
The error reduces to 1, so raising it to an odd power fixes it. -/
theorem odd_lift (sq : I^2 = ⊥) (odd : Odd n)
    (a : base k (A ⧸ I) ⟶ G) (y : base k A ⟶ G)
    (compat : q ≫ y = a^n) (lift : ∃ x : base k A ⟶ G, q ≫ x = a) :
    ∃! z : base k A ⟶ G, q ≫ z = a ∧ z^n = y := by
  obtain ⟨x,hx⟩ := lift
  let d := y * (x^n)⁻¹
  have hd : q ≫ d = 1 := by
    unfold d
    rw [comp_mul,GrpObj.comp_inv,comp_pow,hx,compat,
      mul_inv_cancel]
  have red : q ≫ (d*x) = a := by rw [comp_mul,hd,hx,_root_.one_mul]
  have eq : (d*x)^n = y := by
    rw [mul_pow,odd_on_kernel I sq odd d hd]
    exact inv_mul_cancel_right y _
  exact ⟨d*x,⟨red,eq⟩,fun z hz => odd_lift_unique I sq odd z _
    (hz.1.trans red.symm) (hz.2.trans eq.symm)⟩

end
end ACSP.Inversion.SquareZero
