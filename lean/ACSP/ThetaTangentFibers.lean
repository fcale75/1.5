import ACSP.KernelFiberComparison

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
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 750000



variable (t : Lift C D line)
variable {T W : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ C.overSpace) (s : T ⟶ base k D.R) (z' : T ⟶ C.overSpace)

/-- A central lift commutes on the fibers with translation by
any point of the kernel over any test scheme, including nonreduced ones. -/
theorem central_fibers {A : Type} [CommRing A] [Algebra k A]
    (a : A →ₐ[k] k) {x : D.R →ₐ[k] A}
    (central : Map.square (shiftRight C D line t a) (shiftLeft C D line t a x)
      (shiftLeft C D line t a x) (shiftRight C D line t a)) (d : T ⟶ base k A)
    (w w' : T ⟶ C.overSpace)
    (e : z * ((d ≫ change x) ≫ D.inclusionMap) = z')
    (f : z * (s ≫ D.inclusionMap) = w) (g : z' * (s ≫ D.inclusionMap) = w')
    (h : w * ((d ≫ change x) ≫ D.inclusionMap) = w') :
    move C D line t z' s w' g ≪≫ move C D line t z (d ≫ change x) z' e =
      move C D line t w (d ≫ change x) w' h ≪≫ move C D line t z s w f := by
  obtain ⟨m,hm,hn⟩ := pair_parameters d s
  let i := (includeLeft : A →ₐ[k] A ⊗[k] D.R).comp x
  have hi : m ≫ change i = d ≫ change x := by
    unfold i
    rw [change_comp,← Category.assoc,hm]
  exact pair_move C D line t z s z' (productMap a D.origin)
    i includeRight central (d ≫ change x) m hi hn w w' e f g h

/-- A central tangent lift commutes on the fibers with translation by
any point of the kernel over any test scheme, including nonreduced ones. -/
theorem tangent_parallelogram {x : D.R →ₐ[k] DualNumber k}
    (central : centralTangent C D line t x) (d : T ⟶ base k (DualNumber k))
    (w w' : T ⟶ C.overSpace)
    (e : z * ((d ≫ change x) ≫ D.inclusionMap) = z')
    (f : z * (s ≫ D.inclusionMap) = w) (g : z' * (s ≫ D.inclusionMap) = w')
    (h : w * ((d ≫ change x) ≫ D.inclusionMap) = w') :
    move C D line t z' s w' g ≪≫ move C D line t z (d ≫ change x) z' e =
      move C D line t w (d ≫ change x) w' h ≪≫ move C D line t z s w f := by
  exact central_fibers C D line t z s z' (TrivSqZeroExt.fstHom k k k)
    (x := x) central d w w' e f g h

end
end ACSP.Inversion.UniversalShift
