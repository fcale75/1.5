import ACSP.KernelFiberAction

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
set_option maxHeartbeats 850000



variable (t : Lift C D line)
variable {T W : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ C.overSpace) (s : T ⟶ base k D.R) (z' : T ⟶ C.overSpace)

theorem pair_move {A : Type} [CommRing A] [Algebra k A]
    (a : A →ₐ[k] k) (i j : D.R →ₐ[k] A)
    (central : Map.square (specialized C D line t a (C.scalarAcyclic line A) j)
      (specialized C D line t a (C.scalarAcyclic line A) i)
      (specialized C D line t a (C.scalarAcyclic line A) i)
      (specialized C D line t a (C.scalarAcyclic line A) j))
    (r : T ⟶ base k D.R) (m : T ⟶ base k A)
    (hi : m ≫ change i = r) (hj : m ≫ change j = s)
    (w w' : T ⟶ C.overSpace)
    (e : z * (r ≫ D.inclusionMap) = z')
    (f : z * (s ≫ D.inclusionMap) = w) (g : z' * (s ≫ D.inclusionMap) = w')
    (h : w * (r ≫ D.inclusionMap) = w') :
    move C D line t z' s w' g ≪≫ move C D line t z r z' e =
      move C D line t w r w' h ≪≫ move C D line t z s w f := by
  exact C.onFiber_specialize D.origin a van (C.scalarAcyclic line A) z r pt t z' s m i j hi hj
    central w w' (by rw [universal_inclusion,e]) (by rw [universal_inclusion,f])
    (by rw [universal_inclusion,g]) (by rw [universal_inclusion,h])

end
end ACSP.Inversion.UniversalShift
