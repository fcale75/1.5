import ACSP.DihedralDisplacements

/-! # Multiplication by n acts on the infinitesimal kernel by the scalar n -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
variable (j : base k R ⟶ G) [IsOpenImmersion j.left]
    (incl : Set.range (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G).left ⊆ Set.range j.left)
variable (a b c : R →ₐ[k] A)
    (ha : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b)
    (hc : (Ideal.Quotient.mkₐ k I).comp c = (Ideal.Quotient.mkₐ k I).comp b)

include incl ha in
theorem chart_nsmul (sq : I^2 = ⊥) (hb : change b ≫ j = 1) (n : ℕ) :
    ∃ u : R →ₐ[k] A, (Ideal.Quotient.mkₐ k I).comp u = (Ideal.Quotient.mkₐ k I).comp b ∧
      change u ≫ j = (change a ≫ j)^n ∧ ∀ z, u z - b z = n • (a z - b z) := by
  induction n with
  | zero => exact ⟨b,rfl,by rw [pow_zero,hb],fun z => by rw [zero_smul,sub_self]⟩
  | succ n ih =>
    obtain ⟨u,hu,eq,diff⟩ := ih
    refine ⟨(combine k I sq).comp (tripleMap I u b a hu ha),?_,?_,?_⟩
    · apply AlgHom.ext
      intro z
      let q := Ideal.Quotient.mkₐ k I
      have h₁ : q (u z) = q (b z) := DFunLike.congr_fun hu z
      have h₂ : q (a z) = q (b z) := DFunLike.congr_fun ha z
      change q (u z - b z + a z) = q (b z)
      rw [map_add,map_sub,h₁,h₂,sub_self,zero_add]
    · rw [chart_add I j incl u b a hu ha sq hb,eq,pow_succ]
    intro z
    change u z - b z + a z - b z = _
    rw [add_nsmul,one_nsmul,diff]
    abel

include incl ha in
theorem chart_no_torsion (sq : I^2 = ⊥) (hb : change b ≫ j = 1)
    {n : ℕ} (unit : (n : k) ≠ 0) (kill : (change a ≫ j)^n = 1) : a = b := by
  obtain ⟨u,_,eq,diff⟩ := chart_nsmul I j incl a b ha sq hb n
  have h := cancel_chart j ((eq.trans kill).trans hb.symm)
  subst u
  ext z
  have e := diff z
  rw [sub_self,← Nat.cast_smul_eq_nsmul k] at e
  exact sub_eq_zero.mp ((smul_eq_zero.mp e.symm).resolve_left unit)

theorem kernel_no_torsion (sq : I^2 = ⊥) (x : base k A ⟶ G)
    (hx : change (Ideal.Quotient.mkₐ k I) ≫ x = 1) {n : ℕ}
    (unit : (n : k) ≠ 0) (kill : x^n = 1) : x = 1 := by
  obtain ⟨B,_,_,t,op,mem⟩ := identity_chart G
  have onto := onto_reduction k I sq
  obtain ⟨u,hu⟩ := factor_identity t mem _ onto x hx
  obtain ⟨v,hv⟩ := factor_identity t mem _ onto 1 (comp_one _)
  have e : (Ideal.Quotient.mkₐ k I).comp u = (Ideal.Quotient.mkₐ k I).comp v := by
    apply cancel_chart t
    rw [change_comp,change_comp,Category.assoc,Category.assoc,hu,hv,hx,comp_one]
  rw [← hu,chart_no_torsion I t mem u v e sq hv unit (by rw [hu,kill]),hv]

end
end ACSP.Inversion.SquareZero
