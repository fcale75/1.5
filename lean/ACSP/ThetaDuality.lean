import ACSP.CartierCharacterValues
import ACSP.ClosedDualStabilizer

/-! # The theta commutator for a line bundle with finite stabilizer

The geometric input is the nondegeneracy of the theta pairing
(Mumford, Abelian Varieties, §23). The test here is scheme theoretic.
The input involves neither the cohomology of the line nor any action
of an arithmetic group. -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj
open ProjectivePair.Cech UniversalShift
noncomputable section

/-- For a proper integral commutative group over an algebraically closed
field, the commutator of lifts of translations in the finite stabilizer
distinguishes its points over arbitrary test algebras. We need only the
case of a local kernel algebra. -/
def thetaDuality (k : Type) [Field k] : Prop :=
  ∀ [IsAlgClosed k] (C : FirstSpace k) [GrpObj C.overSpace] [IsCommMonObj C.overSpace]
    [IsProper C.p] [AlgebraicGeometry.IsIntegral C.X]
    (line : LocalFrameMap.locallyFreeOne C.L)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (φ : C.overSpace ⟶ Y) [IsMonHom φ], translationKernel C.L φ →
    ∀ (D : KernelCoordinates φ) [IsLocalRing D.R] (t : Lift C D line)
      (e : (TensorProduct k D.R D.R)ˣ), Ratio C D line t e →
      Cartier.distinctCharacters e.val

set_option maxHeartbeats 4100000
variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] (duality : thetaDuality k)
    (C : FirstSpace k) [GrpObj C.overSpace] [IsCommMonObj C.overSpace]
    [IsProper C.p] [AlgebraicGeometry.IsIntegral C.X]
    (line : LocalFrameMap.locallyFreeOne C.L)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ) [IsLocalRing D.R]

include duality in
theorem thetaDuality.separates (ker : translationKernel C.L φ)
    (h : PicardIdentity C D line) : Separates C D line h := by
  obtain ⟨t⟩ := exists_lift C D line h
  exact Cartier.distinctCharacters.injective _ (duality C line φ ker D t _
    (pairing_value C D line h t))

end
end ACSP.Inversion
