import ACSP.ThetaMatrixScalarAction

/-! # Equivariance from the two squares of bundle maps, up to scalar -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000

namespace BundleRealization
variable {D : KernelCoordinates φ} [IsLocalRing D.R] (G : BundleRealization D H j)
    {m : X ⟶ X} (l : H.LiftOver m) (a : FirstSpace.Map C C)

def conjugatesMap : Prop :=
  ∃ r : G.single.Operator,
    FirstSpace.Map.square a G.single.π G.single.π r.m ∧
    FirstSpace.Map.square (G.P.lift (H.sectionPoint D)).m r.m r.m
      (G.P.lift (H.sectionPoint D ≫ l.act)).m

theorem intertwines_of_map (b : Basis J k V) (h : G.conjugatesMap l a)
    (q : Module.End k V) (c : k) (eq : ∀ x, j (q x) = c • a.pull (j x)) :
    l.intertwines D (G.matrix b) (LinearMap.toMatrixAlgEquiv b q) := by
  let t : Module.End k V := j.symm.toLinearMap.comp (a.pull.comp j.toLinearMap)
  have ht (x : V) : j (t x) = a.pull (j x) := j.apply_symm_apply _
  have qeq : q = c • t := by
    apply LinearMap.ext
    intro x
    apply j.injective
    rw [eq,LinearMap.smul_apply,map_smul,ht]
  obtain ⟨r,sq,act⟩ := h
  have conv : G.conjugates l t := ⟨a,r,ht,sq,act⟩
  rw [qeq,map_smul]
  exact l.intertwines_smul D _ (G.intertwines b l t conv) c

end BundleRealization
end
end ACSP.Inversion.ThetaScheme
