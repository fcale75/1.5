import ACSP.PicardFamilyTwist
import ACSP.CubicPowerInputs

/-! # Passage from the Picard scheme to the products used in the cube theorem

The input is the universal invertible sheaf of Kleiman, The Picard
Scheme, Theorem 4.8 and Exercise 4.3 (with its solution), specialized to
an abelian variety over an algebraically closed field with its origin.
It refers to actual families, without choices of Picard groups.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap PicardSystem
noncomputable section

def poincareExistence (k : Type) [Field k] : Prop :=
  ∀ (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (_ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X),
    ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : IsSeparated Z.hom)
      (_ : LocallyOfFiniteType Z.hom) (L : (X ⨯ Z).left.Modules), locallyFreeOne L ∧
      ∀ (Y : Over (Spec (CommRingCat.of k))) (M : (X ⨯ Y).left.Modules),
        locallyFreeOne M → ∃! f : Y ⟶ Z, FamilyTwist L M f

variable {k : Type} [Field k]
set_option maxHeartbeats 2400000

theorem poincareExistence.universal (h : poincareExistence k)
    (X : Over (Spec (CommRingCat.of k))) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Nonempty (Poincare X) := by
  obtain ⟨Z,sep,lft,L,line,univ⟩ := h X 1
  refine ⟨⟨Z,L,line,?_⟩⟩
  intro Y B C _ _ Q R a
  obtain ⟨f,hf,uniq⟩ := univ Y (R.rep a) (R.line a)
  refine ⟨f,(classifies_iff_twist L line Q R a f).mpr hf,?_⟩
  intro g hg
  exact uniq g ((classifies_iff_twist L line Q R a g).mp hg)

def hasLineClasses (X : Scheme.{0}) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A), Nonempty (PicardSystem X A)

theorem poincareExistence.products (h : poincareExistence k)
    (classes : ∀ X : Scheme.{0}, hasLineClasses X) : picardVarieties k := by
  intro X _ _ _ _
  obtain ⟨A,a,⟨P⟩⟩ := classes X.left
  obtain ⟨B,b,⟨Q⟩⟩ := classes (X ⨯ X).left
  obtain ⟨C,c,⟨R⟩⟩ := classes (X ⨯ X ⨯ X).left
  exact ⟨A,a,P,⟨⟨B,C,Q,R,(h.universal X).some⟩⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech
