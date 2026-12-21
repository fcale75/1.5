import ACSP.SquareZeroDisplacement

/-! # The infinitesimal kernel has exponent two in characteristic two -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] (I : Ideal A)
set_option maxHeartbeats 1800000
local notation "S" => Spec (CommRingCat.of k)
variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable (j : base k R ⟶ G) [IsOpenImmersion j.left]
    (incl : Set.range (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G).left ⊆ Set.range j.left)
variable (a b : R →ₐ[k] A)
    (eq : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b)

include incl in
theorem mix_product (sq : I^2 = ⊥) (hb : change b ≫ j = 1) :
    change (mix I a b eq ![true,false,true]) ≫ j =
    (change (mix I a b eq ![true,false,false]) ≫ j) *
      (change (mix I a b eq ![false,false,true]) ≫ j) := by
  have coord (i : Fin 3) (f : Fin 3 → Bool) :
      change (proj k I i) ≫ change (mix I a b eq f) ≫ j =
        if f i then change a ≫ j else 1 := by
    rw [← Category.assoc,← change_comp,proj_mix]
    split
    · rfl
    · exact hb
  apply triple_ext I j incl sq
  · rw [coord]
    rfl
  intro i
  rw [comp_mul,coord,coord,coord]
  fin_cases i <;> simp

variable [CharP k 2]

include incl in
theorem kernel_in_chart (eq : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b) (sq : I^2 = ⊥) (hb : change b ≫ j = 1) :
    (change a ≫ j)^2 = 1 := by
  have e := congrArg (fun w : base k (triples k I) ⟶ G => change (combine k I sq) ≫ w)
    (mix_product I j incl a b eq sq hb)
  rw [comp_mul,← Category.assoc,← Category.assoc,← Category.assoc,
    ← change_comp,← change_comp,← change_comp,both_mix,first_mix,last_mix,hb] at e
  exact (pow_two _).trans e.symm

theorem kernel_two (sq : I^2 = ⊥) (x : base k A ⟶ G)
    (hx : change (Ideal.Quotient.mkₐ k I) ≫ x = 1) : x^2 = 1 := by
  obtain ⟨B,_,_,t,op,mem⟩ := identity_chart G
  have onto := onto_reduction k I sq
  obtain ⟨u,hu⟩ := factor_identity t mem _ onto x hx
  obtain ⟨v,hv⟩ := factor_identity t mem _ onto 1 (comp_one _)
  have e : (Ideal.Quotient.mkₐ k I).comp u = (Ideal.Quotient.mkₐ k I).comp v := by
    apply cancel_chart t
    rw [change_comp,change_comp,Category.assoc,Category.assoc,hu,hv,hx,comp_one]
  rw [← hu]
  exact kernel_in_chart I t mem u v e sq hv

end
end ACSP.Inversion.SquareZero
