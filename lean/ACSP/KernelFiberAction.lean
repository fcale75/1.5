import ACSP.ShiftFiberComparison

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
set_option maxHeartbeats 4000000



variable (t : Lift C D line)
variable {T W : Over (Spec (CommRingCat.of k))}
    (z : T ⟶ C.overSpace) (s : T ⟶ base k D.R) (z' : T ⟶ C.overSpace)

open Scheme.Modules

theorem universal_inclusion : pt = D.inclusionMap := by
  have e : change (AlgHom.id k D.R) = 𝟙 (base k D.R) :=
    (algSpec (CommRingCat.of k)).map_id _
  change points D.original D.R (AlgHom.id k D.R) ≫ _ = _
  rw [points_apply,e,Category.id_comp]
  rfl

def move (e : z * (s ≫ D.inclusionMap) = z') :
    (pullback z'.left).obj C.L ≅ (pullback z.left).obj C.L :=
  C.onFiber D.origin van z s pt t z' (by rw [universal_inclusion,e])

theorem move_natural (u : W ⟶ T) (w w' : W ⟶ C.overSpace) (m : W ⟶ base k D.R)
    (e : z * (s ≫ D.inclusionMap) = z') (d : w * (m ≫ D.inclusionMap) = w')
    (hw : u ≫ z = w) (hw' : u ≫ z' = w') (hm : u ≫ s = m) :
    Fiber.reindex (congrArg Over.Hom.left hw') (congrArg Over.Hom.left hw)
      (move C D line t z s z' e) = move C D line t w m w' d := by
  unfold move
  exact C.onFiber_natural D.origin van z s pt t z' u w w' m _ _ hw hw' hm

end
end ACSP.Inversion.UniversalShift
