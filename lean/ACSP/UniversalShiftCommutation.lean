import ACSP.UniversalShiftMatrix

/-! # An automorphism fixing the kernel point commutes up to a scalar -/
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

variable (w : Lift C D line) (i : D.R →ₐ[k] D.R ⊗[k] D.R)

variable [CharP k 2] {V : Type} [AddCommGroup V] [Module k V]
    (j : V ≃ₗ[k] C.H1) {J : Type} [Fintype J] [DecidableEq J] (b : Basis J k V)

variable [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    {o : Spec (CommRingCat.of k) ⟶ C.X} (rat : o ≫ C.p = 𝟙 _)

theorem scalar_commutation (a : FirstSpace.Map C C)
    [IsMonHom a.underlying] [IsIso a.f]
    (i : (Scheme.Modules.pullback a.f).obj C.L ≅ C.L) (hi : a.lift = alongSection i)
    (fix : pt ≫ a.underlying = pt)
    (q : Module.End k V) (c : k) (eq : ∀ x, j (q x) = c • a.pull (j x)) :
    let Q := (LinearMap.toMatrixAlgEquiv b q).map (algebraMap k D.R)
    ∃ u : D.Rˣ, Q * (projective C D line w j b rat).M.val =
      u.val • ((projective C D line w j b rat).M.val * Q) := by
  let t : Module.End k V := j.symm.toLinearMap.comp (a.pull.comp j.toLinearMap)
  have ht (x : V) : j (t x) = a.pull (j x) := j.apply_symm_apply _
  have qeq : q = c • t := by
    apply LinearMap.ext
    intro x
    apply j.injective
    rw [eq,LinearMap.smul_apply,map_smul,ht]
  let P := C.scalarProduct D.origin j line van rat
  obtain ⟨r,sq,hr⟩ := P.extend a i hi
  have act : r.m.underlying ≫ (C.fromBase D.origin van).underlying =
      (C.fromBase D.origin van).underlying ≫ a.underlying := by
    ext1
    obtain ⟨e,_⟩ := sq
    exact e.symm
  let s := action C D line w j
  have e : r.m.f ≫ s.m.f = s.m.f ≫ r.m.f :=
    r.commute_translation s P.bijective.2 (C.fromBase D.origin van).underlying P.ρ P.joint
      pt (C.shift_first D.origin van pt) a.underlying act fix
  obtain ⟨u,hu⟩ := r.projective s (C.line_after_change line _) P.bijective hr
    (C.shiftMap_iso D.origin van pt w) e
  rw [r.extend t a ht sq] at hu
  have v := congrArg (LinearMap.toMatrixAlgEquiv (b.baseChange D.R)) hu
  rw [map_mul,map_smul,map_mul,LinearFamily.matrix_baseChange] at v
  let T := LinearMap.toMatrixAlgEquiv b t
  have scale : (LinearMap.toMatrixAlgEquiv b q).map (algebraMap k D.R) =
      algebraMap k D.R c • T.map (algebraMap k D.R) := by
    rw [qeq,map_smul]
    ext i l
    simp only [T,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,_root_.map_mul]
  change T.map (algebraMap k D.R) * s.matrix b =
    u.val • (s.matrix b * T.map (algebraMap k D.R)) at v
  refine ⟨u,?_⟩
  change _ * s.matrix b = u.val • (s.matrix b * _)
  rw [scale,Matrix.smul_mul,Matrix.mul_smul,v,smul_comm]


end
end ACSP.Inversion.UniversalShift
