import ACSP.LargeReflection

/-!
# A symplectic block at the auxiliary place

The local inclusion is extension by the identity in the quaternionic
model. It is a topological embedding, agrees with rational extension,
and contains the diagonal torus on any one of the retained pairs.
-/
namespace ACSP.Hermitian.QuaternionModel
open Sp Module SplitUnitary Topology Matrix
open scoped Matrix Matrix.Norms.Operator
noncomputable section

variable {F D P I J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : I ⊕ J → Fˣ) [Field P] (σ : F →+* P)

theorem local_block (g : (B.hermitian (d ∘ Sum.inl)).group) :
    B.localGroup d σ (B.block d g) =
      (B.localModel σ).block (localDiagonal d σ) (B.localGroup (d ∘ Sum.inl) σ g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) (I ⊕ J)).ext
  intro i
  let x := Pi.basisFun D (I ⊕ J) i
  rw [← basis_map (B.toLocal σ) i]
  change (B.localGroup d σ (B.block d g)).val (B.toLocal σ ∘ x) = _
  rw [localGroup,extendGroup_point]
  funext k
  cases k with
  | inr k => rfl
  | inl k =>
    exact congrFun (extendGroup_point (B.toLocal σ) (B.local_form (d ∘ Sum.inl) σ)
      g (x ∘ Sum.inl)).symm k

namespace Place
variable [NeZero (2:P)] (v : Place B P)

def splitBlock : GroupSp I P →* GroupSp (I ⊕ J) P :=
  (v.rowsAt d).equiv.symm.toMonoidHom.comp
    (((B.localModel v.σ).block (localDiagonal d v.σ)).comp
      (v.rowsAt (d ∘ Sum.inl)).equiv.toMonoidHom)

theorem splitBlock_apply (g : GroupSp I P) :
    (v.rowsAt d).equiv (v.splitBlock d g) =
      (B.localModel v.σ).block (localDiagonal d v.σ) ((v.rowsAt (d ∘ Sum.inl)).equiv g) :=
  MulEquiv.apply_symm_apply _ _

theorem splitMap_block (g : (B.hermitian (d ∘ Sum.inl)).group) :
    v.splitMap d (B.block d g) = v.splitBlock d (v.splitMap (d ∘ Sum.inl) g) := by
  apply (v.rowsAt d).equiv.injective
  rw [splitBlock_apply]
  simp only [splitMap,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  exact local_block d v.σ g

theorem torus_block (a : I ⊕ J → Pˣ) (ha : ∀ j, a (.inr j) = 1) :
    levi (gramMatrix a) ∈ (v.splitBlock d).range := by
  have fix : FixesComplement ((v.rowsAt d).equiv (levi (gramMatrix a))) := by
    intro x hx
    funext k
    apply v.δ.injective
    rw [rowsAt,torus_apply]
    cases k with
    | inl i =>
      rw [show x (.inl i) = 0 from congrFun hx i,map_zero,zero_mul]
    | inr j =>
      rw [ha]
      have e : diagonalPair (1:P) 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalPair]
      simp [e]
  obtain ⟨g,h⟩ := fix.mem
  refine ⟨(v.rowsAt (d ∘ Sum.inl)).equiv.symm g,(v.rowsAt d).equiv.injective ?_⟩
  rw [splitBlock_apply]
  exact (congrArg ((B.localModel v.σ).block (localDiagonal d v.σ))
    ((v.rowsAt (d ∘ Sum.inl)).equiv.apply_symm_apply g)).trans h

end Place

namespace Place
variable {P : Type} [NontriviallyNormedField P] [CharZero P] (v : Place B P)

theorem action_embedding (c : I → Fˣ) : letI := matrixNorm v.δ
    IsEmbedding (fun g : GroupSp I P =>
      (((v.rowsAt c).equiv g).val : (I → B.Local v.σ) → I → B.Local v.σ)) := by
  let := matrixNorm v.δ
  exact model_embedding v.δ.toRingEquiv (Pi.basisFun (B.Local v.σ) I)
    (gramMatrix (localDiagonal c v.σ)) _ v.adj
    ((B.localModel v.σ).split_gram (localDiagonal c v.σ) v.δ)
    (matrixIsometry v.δ).continuous (matrixIsometry v.δ).symm.continuous
    (by rw [Pi.basisFun_equivFun]; exact continuous_id)
    (by rw [Pi.basisFun_equivFun]; exact continuous_id)

theorem block_embedding : IsEmbedding (v.splitBlock d) := by
  let := matrixNorm v.δ
  let V := I ⊕ J → B.Local v.σ
  let action := fun g : GroupSp (I ⊕ J) P => (((v.rowsAt d).equiv g).val : V → V)
  have h : IsEmbedding action := v.action_embedding d
  have small := v.action_embedding (d ∘ Sum.inl)
  have ct : Continuous (v.splitBlock d) := by
    apply h.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro x
    apply continuous_pi
    intro i
    simp only [Function.comp_apply,action,splitBlock_apply]
    cases i with
    | inl i => exact (continuous_apply_apply (x ∘ Sum.inl) i).comp small.continuous
    | inr j => exact continuous_const (y := x (.inr j))
  let read := fun f : V → V => fun x : I → B.Local v.σ => f (pad J x) ∘ Sum.inl
  have cr : Continuous read := continuous_pi fun x =>
    continuous_pi fun i => continuous_apply_apply (pad J x) (Sum.inl i)
  apply IsEmbedding.of_comp ct (cr.comp h.continuous)
  have eq : (read ∘ action) ∘ v.splitBlock d =
      fun g => (((v.rowsAt (d ∘ Sum.inl)).equiv g).val :
        (I → B.Local v.σ) → I → B.Local v.σ) := by
    funext g x
    simp only [Function.comp_apply,action,splitBlock_apply]
    rfl
  rw [eq]
  exact small

end Place
end
end ACSP.Hermitian.QuaternionModel
