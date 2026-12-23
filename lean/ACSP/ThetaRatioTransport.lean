import ACSP.ThetaRatioAt

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)


variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {ψ : C.overSpace ⟶ Z} [IsMonHom ψ]
    [IsCommMonObj C.overSpace] [IsLocalRing D.R]
    (h : translationKernel C.L φ) (h' : translationKernel C.L ψ)
set_option maxHeartbeats 3400000

theorem ratio_retarget (u : (D.R ⊗[k] D.R)ˣ) (t : Lift C D line) (r : Ratio C D line t u) :
    ∃ t' : Lift C (D.retarget h h') line, Ratio C (D.retarget h h') line t' u := by
  apply (ratioAt_iff C (D.retarget h h') line u).mp
  have a := (ratioAt_iff C D line u).mpr ⟨t,r⟩
  have aug : (D.retarget h h').origin = D.origin :=
    augmentation_unique (A := D.R) _ _
  have eq : (D.retarget h h').inclusionMap = D.inclusionMap := D.retarget_inclusion h h'
  exact (congrArg₂ (fun o i => ratioAt C line o i u) aug eq).symm ▸ a

variable [CharP k 2] [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    [IsFinite ψ.left] [Flat ψ.left] [Surjective ψ.left]

theorem separates_via_common_kernel (sep : (D.retarget h h').separatingFamily C.L)
    (p : PicardIdentity C D line) : Separates C D line p := by
  obtain ⟨t⟩ := exists_lift C D line p
  obtain ⟨v,hv⟩ := ratio_retarget C D line h h' _ t (pairing_value C D line p t)
  have : IsLocalRing (D.retarget h h').R := ‹IsLocalRing D.R›
  exact Cartier.distinctCharacters.injective _
    (distinct_of_separating_family C (D.retarget h h') line v sep hv)

end
end ACSP.Inversion.UniversalShift
