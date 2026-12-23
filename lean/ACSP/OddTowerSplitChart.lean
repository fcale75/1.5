import ACSP.BlockPlace

/-! # Coordinates from an arbitrary splitting of the quaternion algebra

A split algebra need not contain a scalar square root of its first
parameter. In particular, over an odd completion where −1 is nonsquare
we use a matrix splitting of the Hamilton algebra directly. -/
namespace ACSP.Hermitian.QuaternionModel
open Sp Module SplitUnitary Topology Matrix
open scoped Matrix Matrix.Norms.Operator
noncomputable section

variable {F D P I J : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

structure SplitAtPlace (B : QuaternionModel F D) (P : Type) [Field P] where
  σ : F →+* P
  δ : B.Local σ ≃ₐ[P] Two P
  adj : ∀ x, δ (star x) = adjugate (δ x)

namespace SplitAtPlace
section
variable (d : I → Fˣ) (i : I) [Field P] (v : SplitAtPlace B P)

abbrev rowsAt := (B.localModel v.σ).standardRows (localDiagonal d v.σ) v.δ v.adj

def splitMap : (B.hermitian d).group →* GroupSp I P :=
  (v.rowsAt d).equiv.symm.toMonoidHom.comp (B.localGroup d v.σ)

theorem map_point [CharZero D] :
    v.splitMap d (B.pointAt d i) = levi (gramMatrix (Place.signs P i)) := by
  apply (v.rowsAt d).equiv.injective
  change (v.rowsAt d).equiv ((v.rowsAt d).equiv.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local v.σ) I).ext
  intro j
  let b := Pi.basisFun (B.Local v.σ) I
  change (B.localGroup d v.σ (B.pointAt d i)).val (b j) = _
  rw [show b j = _ from (basis_map (B.toLocal v.σ) j).symm,localGroup,extendGroup_point,
    pointAt,Form.point_apply]
  by_cases e : j = i
  · subst j
    rw [Form.flip_self (B.norm_axis_ne d i),basis_map]
    exact ((B.localModel v.σ).torus_fixes (localDiagonal d v.σ) v.δ v.adj (Place.signs P i)
      (i := i) (by simp [Place.signs])).symm
  rw [Form.flip_perp (by rw [pair_axis]; simp [Pi.basisFun_apply,Ne.symm e])]
  have neg : B.toLocal v.σ ∘ (-Pi.basisFun D I j) = -b j := by
    rw [show b j = _ from (basis_map (B.toLocal v.σ) j).symm]
    funext k
    simp
  rw [neg,basis_map]
  exact ((B.localModel v.σ).torus_negates (localDiagonal d v.σ) v.δ v.adj (Place.signs P i)
    (i := j) (by simp [Place.signs,e])).symm

theorem point_signs [CharZero D] [NeZero (2:P)] {j : I} (ne : j ≠ i) :
    ∃ x y : Vec I P, x ≠ 0 ∧ y ≠ 0 ∧
      act (v.splitMap d (B.pointAt d i)) x = x ∧ act (v.splitMap d (B.pointAt d i)) y = -y := by
  rw [map_point]
  let u (k : I) : Vec I P := Pi.single (.inl k) 1
  have nz (k : I) : u k ≠ 0 := by
    intro h
    simpa [u] using congrFun h (.inl k)
  refine ⟨u i,u j,nz i,nz j,?_,?_⟩ <;> funext k <;> cases k with
  | inl k =>
    by_cases h : k = i <;> by_cases e : k = j <;>
      simp_all [u,torus_left,Place.signs]
  | inr k => simp [u,torus_right]

end

variable (d : I ⊕ J → Fˣ)
section
variable [Field P] (v : SplitAtPlace B P)
def splitBlock : GroupSp I P →* GroupSp (I ⊕ J) P :=
  (v.rowsAt d).equiv.symm.toMonoidHom.comp
    (((B.localModel v.σ).block (localDiagonal d v.σ)).comp
      (v.rowsAt (d ∘ Sum.inl)).equiv.toMonoidHom)

theorem splitBlock_apply (g : GroupSp I P) :
    (v.rowsAt d).equiv (v.splitBlock d g) =
      (B.localModel v.σ).block (localDiagonal d v.σ) ((v.rowsAt (d ∘ Sum.inl)).equiv g) :=
  MulEquiv.apply_symm_apply _ _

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

end

variable {P : Type} [NontriviallyNormedField P] (v : SplitAtPlace B P)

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

end SplitAtPlace
end
end ACSP.Hermitian.QuaternionModel
