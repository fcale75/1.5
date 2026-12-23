import ACSP.ThetaComparisonWitness

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
open ProjectivePair.Cech PicardSystem
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)

def comparison (L : X.left.Modules) (H : (X ⨯ Y).left.Modules) (M : X.left.Modules) : Prop :=
  Nonempty (TensorPairing
    ((Scheme.Modules.pullback (prod.map (𝟙 X) φ).left).obj H)
    ((Scheme.Modules.pullback (prod.snd : X ⨯ X ⟶ X).left).obj M)
    ((Scheme.Modules.pullback ((prod.fst : X ⨯ X ⟶ X) * prod.snd).left).obj L))

/-- The family on the dual separates the kernel points over the dual numbers. -/
def separatingFamily (L : X.left.Modules) : Prop :=
  ∃ (H : (X ⨯ Y).left.Modules) (M : X.left.Modules),
    LocalFrameMap.locallyFreeOne H ∧ LocalFrameMap.locallyFreeOne M ∧
    comparison (φ := φ) L H M ∧
    ∀ x : D.R →ₐ[k] DualNumber k, trivialAt H (change x ≫ D.inclusionMap) →
      x = (Algebra.ofId k (DualNumber k)).comp D.origin

end
end ACSP.Inversion.KernelCoordinates

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

include D in
theorem DualVariety.separating_family [IsCommMonObj X] [IsCommMonObj Y]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (p : X ⟶ Y) [IsMonHom p] (g : Y ⟶ X) [IsMonHom g]
    (n : ℕ) (odd : Odd n) (pg : p ≫ g = (𝟙 X)^n) (gp : g ≫ p = (𝟙 Y)^n)
    (b : B) (K : KernelCoordinates (E.polar b)) [IsLocalRing K.R] :
    K.separatingFamily (Q.rep b) := by
  obtain ⟨L,M,l,m,pair,sep⟩ := D.comparison_witness E a pr sym p g n pg gp b
  refine ⟨L,M,l,m,pair,fun x hx => ?_⟩
  exact (K.kernel_point_zero x).mp (sep _ (K.odd_tangent x odd) hx)

end
end ACSP.Polarization
