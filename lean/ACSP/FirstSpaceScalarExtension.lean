import ACSP.FirstSpaceOverAlgebra

/-! # Constructing the comparison isomorphism for the cohomology of a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open ACSP.TwoLines.FiniteKernel CategoryTheory.Limits
variable (C : FirstSpace k) (a : A →ₐ[k] k)

variable [CharP k 2] [FiniteDimensional k A]
    {V : Type} [AddCommGroup V] [Module k V] (j : V ≃ₗ[k] C.H1)
    (line : LocalFrameMap.locallyFreeOne C.L) (van : affineAcyclic (C.scalarLine A))

omit [CharP k 2] [FiniteDimensional k A] in
theorem pullback_square :
    IsPullback (C.fromBase a van).f (C.fromScalars a van).projection.left C.p (base k A).hom := by
  rw [C.second_projection]
  exact IsPullback.of_hasPullback C.p (base k A).hom

def scalarExtension (line : LocalFrameMap.locallyFreeOne C.L) : BaseChange j A where
  space := C.overAlgebra a van
  P := C.fromScalars a van
  π := C.fromBase a van
  bijective := (C.fromScalars a van).comparison_bijective _ j (C.pullback_square a van)
    line (Iso.refl _) rfl

def scalarPull : (C.scalarExtension a j van line).PullbackData where
  cart := C.pullback_square a van
  line := Iso.refl _
  along := rfl

def scalarProduct [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    {e : Spec (CommRingCat.of k) ⟶ C.X} (rat : e ≫ C.p = 𝟙 _) :
    (C.scalarExtension a j van line).ProductData :=
  (C.scalarPull a j line van).product rat

end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
