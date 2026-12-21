import ACSP.ReducedFiberProduct
import ACSP.ProperPointMaps

/-! # Detecting commutativity on rational points -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom] [IsReduced X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
theorem comm_of_points {M : Type} [CommGroup M] (e : M ≃* (pt ⟶ X)) :
    IsCommMonObj X := by
  have : IsReduced (X ⊗ X).left := reduced_product X.hom X.hom
  have : IsProper (X ⊗ X).hom := by
    change IsProper (Limits.pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have p : fst X X * snd X X = snd X X * fst X X := by
    apply proper_ext
    intro x
    rw [comp_mul, comp_mul]
    obtain ⟨a,ha⟩ := e.surjective (x ≫ fst X X)
    obtain ⟨b,hb⟩ := e.surjective (x ≫ snd X X)
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro Z
  refine ⟨⟨fun a b => ?_⟩⟩
  simpa only [comp_mul, lift_fst, lift_snd] using
    congrArg (fun f => lift a b ≫ f) p

end
end ACSP.Inversion.SquareZero
