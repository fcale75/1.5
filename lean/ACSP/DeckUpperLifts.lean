import ACSP.DeckMultiplication

/-! # Lifts on the pullback by the square of the level -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

theorem replacement {a : kˣ} {e : y ≫ f = f} (i : M ≅ N)
    (val : value p f N L e a) : value p f M L e a := by
  obtain ⟨j,hj⟩ := val
  refine ⟨(pullback f).mapIso i ≪≫ j,?_⟩
  have eq : scalarMap p M a.val ≫ i.hom = i.hom ≫ scalarMap p N a.val := by
    ext U z
    exact (i.hom.app_smul (scalars p U a.val) z)
  rw [PointImage.along_pre,overComp,Category.assoc,← Category.assoc (scalarMap _ _ _),eq,
    Category.assoc]
  exact congrArg (fun z => i.hom ≫ z) hj

open MonObj OddCohomology
variable {G : Type} [AddCommGroup G] {A : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [IsCommMonObj A]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))

theorem upper {B : A.left.Modules} (j : OddIndex) (x y : PointGroup G j)
    (s t' : PointGroup G (j*j))
    (hs : (j*j).n • s.toAdd.val = x.toAdd.val) (ht : j.n • t'.toAdd.val = y.toAdd.val)
    {a : kˣ} (e : translate u y.toAdd.val ≫ times A (j*j) = times A (j*j))
    (test : value A.hom (times A (j*j)) ((pullback (translate u x.toAdd.val)).obj B) B e a) :
    ∃ g h : (motions u (j*j)).Pair (OddCohomology.bundle B (j*j)),
      g.x = s ∧ h.x = t'^j.n ∧ g*h = Motions.Pair.scalarsIn a * (h*g) := by
  have b := move_times u s.toAdd.val (j*j)
  rw [hs] at b
  have m := power_move u t' j.n
  rw [ht] at m
  have d : (motions u (j*j)).move (t'^j.n) ≫ times A (j*j) = times A (j*j) := by rw [m,e]
  apply lifts (motions u (j*j)) (Over.w ((𝟙 A)^(j*j).n))
    (Over.w (rightTranslate (u (.ofAdd x.toAdd.val)))) s (t'^j.n) b d
  exact (show ∀ (l : A.left ⟶ A.left), l = translate u y.toAdd.val →
      ∀ el : l ≫ times A (j*j) = times A (j*j),
      value A.hom (times A (j*j)) ((pullback (translate u x.toAdd.val)).obj B) B el a
    from by rintro l rfl' el; subst l; exact test) _ m d

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
