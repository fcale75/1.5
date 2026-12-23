import ACSP.UniversalTranslationTest

/-! # The translation kernel of an exterior product -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable [GrpObj X] [IsProper X.hom] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    [IsAlgClosed k] [CharP k 2]
    {J : Type} [Fintype J] (p : J → (P ⟶ X))
    (lim : IsLimit (Fan.mk (f := fun _ : J => X) P p))
    (R : PicardSystem X.left A) (Q : PicardSystem P.left B) (a : A)

omit [GrpObj X] [IsProper X.hom] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    [IsAlgClosed k] [CharP k 2] in
theorem restrict_sum (V : PicardSystem U.left C) (v : U ⟶ P) :
    Q.pullClass V v.left (∑ j, R.pullClass Q (p j).left a) =
      ∑ j, R.pullClass V (v ≫ p j).left a := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (R.pull_comp Q V (p j).left v.left a).symm

include lim in
theorem coordinate_test [GrpObj P] (x : T ⟶ P)
    (h : stabilizes Q (∑ j, R.pullClass Q (p j).left a) x) (i : J) :
    stabilizes R a ((x ≫ p i) / ((1 : T ⟶ P) ≫ p i)) := by
  intro U C cg V u v w
  let l (z : U ⟶ X) : U ⟶ P :=
    Fan.IsLimit.lift lim fun j => if j = i then z else 1
  have e (z : U ⟶ X) (j : J) :
      l z ≫ p j = if j = i then z else 1 := Fan.IsLimit.fac lim _ j
  have eq := h U V u (l v) (l w)
  simp only [restrict_sum p R Q a, translate, e] at eq
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at eq
  · rw [GrpObj.comp_div, ← Category.assoc, ← Category.assoc u, comp_one]
    simpa only [ite_true, sub_eq_zero] using eq
  · intro j _ ne
    simp only [ite_eq_right ne, sub_self]
  · simp

include lim in
theorem product_kernel (h : trivialKernel X (R.rep a)) :
    trivialKernel P (Q.rep (∑ j, R.pullClass Q (p j).left a)) := by
  intro gp C cg V b iso T x hx
  have test := change_rep Q V _ b iso.some x hx
  apply Fan.IsLimit.hom_ext lim
  intro i
  exact div_eq_one.mp (h R a ⟨Iso.refl _⟩ _ (coordinate_test p lim R Q a x test i))

end
end ACSP.Polarization
