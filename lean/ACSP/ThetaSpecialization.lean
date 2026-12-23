import ACSP.PrimeRootDetection
import ACSP.InvertibleMultiplication
import ACSP.DihedralPointPerfection
import ACSP.DihedralFirstStabilizer

/-! # From the commutator on the stabilizer scheme to its values at points

The coordinate algebra need not be reduced. A character of order
invertible in the field is determined by its values on geometric points.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2800000

/-- Shin, Lemma 2.8, evaluated on a rational first point and the
universal second point of a finite stabilizer. The coefficients of
the commutator are units in its coordinate ring. -/
def thetaCharacters (k : Type) [Field k] [IsAlgClosed k] : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] (L : X.left.Modules),
    locallyFreeOne L →
    ∀ (M : Motions X.hom (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)),
    (∀ z, M.move z = (rightTranslate z).left) →
    let π : Motions.Pair M L →* _ := Motions.Pair.projection
    Finite π.range →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : FiniteDimensional k R)
      (e : (R →ₐ[k] k) ≃ π.range) (c : Motions.Pair M L →* Rˣ),
      (∀ t, c t = 1 ↔ π t = 1) ∧
      ∀ t u, Commute t u → ∀ p, (e p).val = π u → p (c t).val = 1

theorem thetaCharacters.on_points (r : ℕ) [Fact r.Prime] {k : Type} [Field k]
    [IsAlgClosed k] [CharP k r] (duality : thetaCharacters k) : pointPerfection k := by
  intro X _ _ _ L line M moves n unit stab t central
  have := PrimeProduct.commutes X r
  let π : Motions.Pair M L →* _ := Motions.Pair.projection
  have kill (g : Motions.Pair M L) : (π g)^n = 1 :=
    (stab _).mp ((M.projection_image L _).mpr ⟨g,rfl⟩)
  have finite : Finite π.range := by
    have := PrimeProduct.finite_torsion X unit
    let j : π.range → {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X // x^n = 1} :=
      fun x => ⟨x.val,by obtain ⟨g,hg⟩ := x.property; rw [← hg]; exact kill g⟩
    exact Finite.of_injective j fun x y h =>
      Subtype.ext (congrArg (fun z => z.val) h)
  obtain ⟨R,ring,alg,fd,e,c,ker,eval⟩ := duality X L line M moves finite
  apply (ker t).mp
  apply root_detected_on_points unit
  · rw [← map_pow,ker,map_pow,kill]
  intro p
  obtain ⟨g,hg⟩ := (e p).property
  exact eval t g (central g) p hg.symm

end
end ACSP.Arithmetic.Dihedral
