import ACSP.ThetaProjectiveLaw
import ACSP.FirstSpaceCommutation

/-! # The projective matrix commutes with pullback up to scalar -/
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
set_option maxHeartbeats 2300000

variable (D : KernelCoordinates φ) [IsLocalRing D.R]
local notation "R₂" => D.R ⊗[k] D.R

namespace BundleRealization
variable {D} (G : BundleRealization D H j) (b : Basis J k V)


abbrev translation := G.P.lift (H.sectionPoint D)

def commutesAbove (a : FirstSpace.Map C C) : Prop :=
  ∃ r : G.single.Operator, FirstSpace.Map.square a G.single.π G.single.π r.m ∧
    IsIso r.m.lift ∧ r.m.f ≫ G.translation.m.f = G.translation.m.f ≫ r.m.f

theorem scalar_commutation (line : LineBundle G.single.space.L)
    (bij : Function.Bijective G.single.P.sections) (iso : IsIso G.translation.m.lift)
    (a : FirstSpace.Map C C) (h : G.commutesAbove a)
    (q : Module.End k V) (c : k) (eq : ∀ x, j (q x) = c • a.pull (j x)) :
    let Q := (LinearMap.toMatrixAlgEquiv b q).map (algebraMap k D.R)
    ∃ u : D.Rˣ, Q * (G.projective b).M.val = u.val • ((G.projective b).M.val * Q) := by
  let t : Module.End k V := j.symm.toLinearMap.comp (a.pull.comp j.toLinearMap)
  have ht (x : V) : j (t x) = a.pull (j x) := j.apply_symm_apply _
  have qeq : q = c • t := by
    apply LinearMap.ext
    intro x
    apply j.injective
    rw [eq,LinearMap.smul_apply,map_smul,ht]
  obtain ⟨r,sq,hr,e⟩ := h
  obtain ⟨u,hu⟩ := r.projective G.translation line bij hr iso e
  rw [r.extend t a ht sq] at hu
  have v := congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange D.R)) hu
  rw [map_mul,map_smul,map_mul,LinearFamily.matrix_baseChange] at v
  let T := LinearMap.toMatrixAlgEquiv b t
  have scale : (LinearMap.toMatrixAlgEquiv b q).map (algebraMap k D.R) =
      algebraMap k D.R c • T.map (algebraMap k D.R) := by
    rw [qeq,map_smul]
    ext i l
    simp only [T,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,_root_.map_mul]
  change T.map (algebraMap k D.R) * G.matrix b =
    u.val • (G.matrix b * T.map (algebraMap k D.R)) at v
  refine ⟨u,?_⟩
  change _ * G.matrix b = u.val • (G.matrix b * _)
  rw [scale,Matrix.smul_mul,Matrix.mul_smul,v,smul_comm]

end BundleRealization
end
end ACSP.Inversion.ThetaScheme
