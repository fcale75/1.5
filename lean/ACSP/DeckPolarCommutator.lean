import ACSP.DeckTateLevels
import ACSP.DeckPolarization

/-! # A character of a translated bundle as a theta commutator -/
namespace ACSP.Inversion.ProjectivePair.Cech.DeckValue
open AlgebraicGeometry CategoryTheory MonObj Scheme.Modules LocalFrameMap OddCohomology
noncomputable section
variable {k G : Type} [Field k] [AddCommGroup G]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A]
    [IsProper A.hom] [AlgebraicGeometry.IsIntegral A.left]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))
    {B P : A.left.Modules}
set_option maxHeartbeats 1600000

theorem polar_commutator (line : locallyFreeOne B) (dual : locallyFreeOne P)
    (j : OddIndex) (inv : (motions u j).preserves (OddCohomology.bundle B j))
    (s y : PointGroup G j) {x : G} (hs : j.n • s.toAdd.val = x)
    (hy : j.n • y.toAdd.val = 0)
    (T : TensorPairing B P ((pullback (translate u x)).obj B)) :
    ∃ (a : kˣ) (g h : (motions u j).Pair (OddCohomology.bundle B j)),
      atPoint u j P y.toAdd.val a ∧ g.x = s ∧ h.x = y ∧
      g*h = Motions.Pair.scalarsIn a * (h*g) := by
  have b := move_times u s.toAdd.val j
  rw [hs] at b
  have e := fixed u (j := j) hy
  obtain ⟨i⟩ := inv s
  let t : (pullback (times A j)).obj ((pullback (translate u x)).obj B) ≅
      (pullback (times A j)).obj B := transitionIso B rfl ≪≫ (transitionIso B b).symm ≪≫ i
  obtain ⟨a,val⟩ := exists_value (OddCohomology.identity_rat (X := A)) (Over.w ((𝟙 A)^j.n))
    (free_bundle B line j) t e
  obtain ⟨g,h,hg,hh,eq⟩ := lifts (motions u j) (Over.w ((𝟙 A)^j.n))
    (Over.w (rightTranslate (u (.ofAdd x)))) s y b e val
  exact ⟨a,g,h,⟨e,cancel T line dual val⟩,hg,hh,eq⟩

end
end ACSP.Inversion.ProjectivePair.Cech.DeckValue
