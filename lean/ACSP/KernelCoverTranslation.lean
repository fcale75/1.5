import ACSP.FlatFrameDescent
import ACSP.PolarKernelCoordinates

/-! # Descent under a base change of an isogeny

The two projections of the fiber square are the first projection and
translation by the universal point of the scheme kernel.
-/
namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k]
    {X Y U V : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    {a : U ⟶ X} {f : U ⟶ V} {b : V ⟶ Y} (sq : IsPullback a f φ b)
set_option maxHeartbeats 2500000

def inclusionMap : base k D.R ⟶ X := D.original.hom ≫ equalizer.ι φ 1

omit [GrpObj X] [IsMonHom φ] in
theorem inclusionMap_zero : D.inclusionMap ≫ φ = 1 := by
  rw [inclusionMap,Category.assoc,equalizer.condition,comp_one,comp_one]

instance : Mono D.inclusionMap := by
  unfold inclusionMap
  infer_instance

theorem factor_difference {T : Over (Spec (CommRingCat.of k))} (x y : T ⟶ X)
    (h : x ≫ φ = y ≫ φ) :
    ∃ t : T ⟶ base k D.R, x * (t ≫ D.inclusionMap) = y := by
  have e : (x⁻¹ * y) ≫ φ = (x⁻¹ * y) ≫ (1 : X ⟶ Y) := by
    rw [mul_comp,GrpObj.inv_comp,h,inv_mul_cancel,comp_one]
  refine ⟨equalizer.lift _ e ≫ D.original.inv,?_⟩
  rw [inclusionMap,Category.assoc,Iso.inv_hom_id_assoc,equalizer.lift_ι,mul_inv_cancel_left]

def kernelAction (sq : IsPullback a f φ b) : U ⨯ base k D.R ⟶ U :=
  sq.lift ((prod.fst ≫ a) * (prod.snd ≫ D.inclusionMap)) (prod.fst ≫ f)
    (by rw [mul_comp,Category.assoc,Category.assoc,D.inclusionMap_zero,comp_one,
            _root_.mul_one,sq.w,Category.assoc])

theorem kernelAction_first :
    D.kernelAction sq ≫ a = (prod.fst ≫ a) * (prod.snd ≫ D.inclusionMap) :=
  sq.lift_fst _ _ _

theorem kernelAction_second : D.kernelAction sq ≫ f = prod.fst ≫ f :=
  sq.lift_snd _ _ _

end
end ACSP.Inversion.KernelCoordinates
