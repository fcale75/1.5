import ACSP.ThetaCommonKernel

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

variable {A : Type} [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (o : A →ₐ[k] k) (i : base k A ⟶ C.overSpace)
local notation "A₂" => A ⊗[k] A
local notation "orig" => productMap o o
local notation "van" => C.scalarAcyclic line A
local notation "van₂" => C.scalarAcyclic line (A₂)
set_option maxHeartbeats 3600000

/-- A description of the ratio using just the inclusion and the augmentation. -/
def ratioAt (u : (A₂)ˣ) : Prop :=
  ∃ t : C.ShiftIso o van i,
    let f := fun r : A →ₐ[k] A₂ =>
      C.shiftMap orig van₂ (change r ≫ i) (C.shiftExtension o orig van van₂ i r t)
    ∃ e : (f includeLeft).f ≫ (f includeRight).f = (f includeRight).f ≫ (f includeLeft).f,
      (f includeLeft).HasRatio (C.fromScalars orig van₂) (f includeRight) e u

variable [IsCommMonObj C.overSpace]

theorem ratioAt_iff (u : (D.R ⊗[k] D.R)ˣ) :
    ratioAt C line D.origin D.inclusionMap u ↔ ∃ t : Lift C D line, Ratio C D line t u := by
  rw [← universal_inclusion C D]
  constructor
  · rintro ⟨t,e,h⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨t,commute C D line t,h⟩

end
end ACSP.Inversion.UniversalShift
