import ACSP.SquareZeroKernel

/-! # Adding arbitrary displacements at the identity in a square-zero thickening -/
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

def tripleMap
    (ha : (Ideal.Quotient.mkₐ k I).comp a = (Ideal.Quotient.mkₐ k I).comp b)
    (hc : (Ideal.Quotient.mkₐ k I).comp c = (Ideal.Quotient.mkₐ k I).comp b) :
    R →ₐ[k] triples k I :=
  (AlgHom.pi ![a,b,c]).codRestrict (triples k I) (by
    intro z i
    fin_cases i
    · exact DFunLike.congr_fun ha z
    · rfl
    exact DFunLike.congr_fun hc z)

theorem triple_proj (i : Fin 3) :
    (proj k I i).comp (tripleMap I a b c ha hc) = ![a,b,c] i := by
  apply AlgHom.ext
  intro z
  rfl

include incl in
theorem triple_product (sq : I^2 = ⊥) (hb : change b ≫ j = 1) :
    change (tripleMap I a b c ha hc) ≫ j =
    (change (mix I a b ha ![true,false,false]) ≫ j) *
      (change (mix I c b hc ![false,false,true]) ≫ j) := by
  apply triple_ext I j incl sq
  · rw [← Category.assoc,← change_comp,triple_proj]
    exact hb
  intro i
  rw [comp_mul,← Category.assoc,← Category.assoc,← Category.assoc,
    ← change_comp,← change_comp,← change_comp,triple_proj,proj_mix,proj_mix]
  fin_cases i <;> simp [hb]

include incl in
theorem chart_add (sq : I^2 = ⊥) (hb : change b ≫ j = 1) :
    change ((combine k I sq).comp (tripleMap I a b c ha hc)) ≫ j =
      (change a ≫ j) * (change c ≫ j) := by
  rw [change_comp,Category.assoc,triple_product I j incl a b c ha hc sq hb,comp_mul,
    ← Category.assoc,← Category.assoc,← change_comp,← change_comp,first_mix,last_mix]

end
end ACSP.Inversion.SquareZero
