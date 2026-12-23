import ACSP.DihedralInfinitesimalPower

/-! # Correcting a lift by an inverse power on the infinitesimal kernel -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

theorem kernel_scalar_one (sq : I^2 = ⊥) (x : base k A ⟶ G)
    (hx : change (Ideal.Quotient.mkₐ k I) ≫ x = 1) {n : ℕ}
    (one : (n : k) = 1) : x^n = x := by
  obtain ⟨B,_,_,t,op,mem⟩ := identity_chart G
  have onto := onto_reduction k I sq
  obtain ⟨u,hu⟩ := factor_identity t mem _ onto x hx
  obtain ⟨v,hv⟩ := factor_identity t mem _ onto 1 (comp_one _)
  have e : (Ideal.Quotient.mkₐ k I).comp u = (Ideal.Quotient.mkₐ k I).comp v := by
    apply cancel_chart t
    rw [change_comp,change_comp,Category.assoc,Category.assoc,hu,hv,hx,comp_one]
  obtain ⟨a,_,eq,diff⟩ := chart_nsmul I t mem u v e sq hv n
  have h : a = u := by
    ext z
    have hz := diff z
    rw [← Nat.cast_smul_eq_nsmul k,one,one_smul] at hz
    exact sub_left_injective hz
  rw [← hu,← eq,h]

variable [IsCommMonObj G] {n m : ℕ}
local notation "q" => change (Ideal.Quotient.mkₐ k I)

theorem power_lift (sq : I^2 = ⊥) (inv : ((m*n : ℕ) : k) = 1)
    (a : base k (A ⧸ I) ⟶ G) (y : base k A ⟶ G)
    (compat : q ≫ y = a^n) (lift : ∃ x : base k A ⟶ G, q ≫ x = a) :
    ∃! z : base k A ⟶ G, q ≫ z = a ∧ z^n = y := by
  obtain ⟨x,hx⟩ := lift
  let d := y * (x^n)⁻¹
  have hd : q ≫ d = 1 := by
    unfold d
    rw [comp_mul,GrpObj.comp_inv,comp_pow,hx,compat,mul_inv_cancel]
  have red : q ≫ (d^m*x) = a := by rw [comp_mul,comp_pow,hd,one_pow,hx,_root_.one_mul]
  have eq : (d^m*x)^n = y := by
    rw [mul_pow,← pow_mul,kernel_scalar_one I sq d hd inv]
    exact inv_mul_cancel_right y _
  refine ⟨_,⟨red,eq⟩,fun z hz => ?_⟩
  have e : q ≫ (z * (d^m*x)⁻¹) = 1 := by rw [comp_mul,GrpObj.comp_inv,hz.1,red,mul_inv_cancel]
  apply mul_inv_eq_one.mp
  rw [← kernel_scalar_one I sq _ e inv,Nat.mul_comm,pow_mul,mul_pow,inv_pow,hz.2,eq,
    mul_inv_cancel,one_pow]

end
end ACSP.Inversion.SquareZero
