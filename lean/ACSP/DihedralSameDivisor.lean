import ACSP.DihedralTranslatedPair

/-! # A divisor determines its line bundle, and the origin divisor is symmetric -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X : Scheme.{0}} {k : Type} [Field k]
    {z : Spec (CommRingCat.of k) ⟶ X} {U : X.Opens} {K N L : X.Modules}
open CategoryTheory.Limits hiding pullback
variable {A : Type} [AddCommGroup A] (P : PicardSystem X A)
    [AlgebraicGeometry.IsIntegral X] {a b : A}
    {s : Γ(P.rep a,⊤)} {t : Γ(P.rep b,⊤)}

def dualKernel (cut : CutsOut (L := P.rep a) s z) (nd : ¬ IsDominant z) :
    P.rep (-a) ≅ kernel (LocalFrameMap.pull z (P.rep 0)) := by
  let T := (P.product (-a) a).transport (Iso.refl _) (Iso.refl _)
    (eqToIso (congrArg P.rep (neg_add_cancel a)))
  rw [← along_refl]
  exact twistedKernel T cut _ (P.line a) nd (P.line (-a))

theorem same_divisor (nd : ¬ IsDominant z)
    (ha : CutsOut (L := P.rep a) s z) (hb : CutsOut (L := P.rep b) t z) : a = b :=
  neg_injective (P.faithful _ _ ⟨dualKernel P ha nd ≪≫ (dualKernel P hb nd).symm⟩)

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech

namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open SectionDivisor
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [AlgebraicGeometry.IsIntegral E.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) {a : A}
    {s : Γ(P.rep a,⊤)} (cut : CutsOut (L := P.rep a) s (identityPoint E))

include cut in
theorem origin_symmetric (nd : ¬ IsDominant (identityPoint E)) :
    P.pullClass P (inverseMap E) a = a :=
  same_divisor P nd (inverse_cut P cut) cut

end
end ACSP.Arithmetic.Dihedral
