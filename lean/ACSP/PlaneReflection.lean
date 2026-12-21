import ACSP.StandardRows
import ACSP.SplitPlane
import ACSP.PointReflection

/-!
# One split identification for the reflection and both auxiliary tori

At each split place the point reflection in the first basis vector
has signs +, −, − on the three pairs. The coordinate torus fixes
the last quaternionic basis vector. The determinant-one torus is in
the local special unitary group for the original quadratic field.
-/
namespace ACSP.Hermitian.QuaternionModel
open Sp SplitUnitary Matrix Module Detection
open scoped Matrix
noncomputable section
variable {F P D : Type*} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : Fin 3 → Fˣ)

theorem first_norm :
    (B.hermitian d).h (Pi.basisFun D (Fin 3) 0) (Pi.basisFun D (Fin 3) 0) ≠ 0 := by
  rw [pair_axis]
  simp [Pi.basisFun_apply]

def basePoint [CharZero D] : (B.hermitian d).group := Form.point (B.first_norm d)

variable [Field P] [NeZero (2:P)] (σ : F →+* P)
    {r : P} (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0)

def atSplit (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0) :
    GroupSp (Fin 3) P ≃* (B.planeAt d σ).group :=
  ((B.localModel σ).standardRows (localDiagonal d σ)
    (quaternionSplitting (B.localModel σ) root nr nb)
    (quaternion_adj (B.localModel σ) root nr nb)).equiv

theorem atSplit_special :
    ((B.atSplit d σ root nr nb).toMonoidHom.comp
      (levi.comp (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 3) P →* _))).range =
      B.localSpecial d σ root nr nb := by
  let δ := quaternionSplitting (B.localModel σ) root nr nb
  have adj := quaternion_adj (B.localModel σ) root nr nb
  let b := Pi.basisFun (B.Local σ) (Fin 3)
  let G := gramMatrix (localDiagonal d σ)
  have C := ground_coordinates δ (B.planeAt d σ) b G adj
    ((B.localModel σ).gram_eq (localDiagonal d σ))
  rw [← show C.inclusion.range = B.localSpecial d σ root nr nb from C.range]
  congr 1
  exact MonoidHom.ext (levi_compatibility δ.toRingEquiv b G _ (diagonalEmbedding_apply δ)
    (B.planeAt d σ) C adj)

theorem atSplit_coordinate (a : Pˣ) :
    (B.atSplit d σ root nr nb (levi (gramMatrix ![1,a,1]))).val
      (Pi.basisFun (B.Local σ) (Fin 3) 2) = Pi.basisFun (B.Local σ) (Fin 3) 2 :=
  (B.localModel σ).torus_fixes (localDiagonal d σ)
    (quaternionSplitting (B.localModel σ) root nr nb)
    (quaternion_adj (B.localModel σ) root nr nb) ![1,a,1] rfl

theorem atSplit_unitary (a : Pˣ) :
    B.atSplit d σ root nr nb (levi (SpecialLinearGroup.toGL (positivePair a))) ∈
      B.localSpecial d σ root nr nb := by
  rw [← atSplit_special]
  exact ⟨positivePair a,rfl⟩

variable [CharZero D]

omit [NeZero (2:P)] in
theorem local_point_basis (i : Fin 3) :
    (B.localGroup d σ (B.basePoint d)).val (Pi.basisFun (B.Local σ) (Fin 3) i) =
      if i = 0 then Pi.basisFun (B.Local σ) (Fin 3) i else -Pi.basisFun (B.Local σ) (Fin 3) i := by
  rw [← basis_map (B.toLocal σ) i,localGroup,extendGroup_point,basePoint,Form.point_apply]
  split
  · subst i
    rw [Form.flip_self (B.first_norm d)]
  next h =>
    rw [Form.flip_perp (by rw [pair_axis]; simp [Pi.basisFun_apply,Ne.symm h])]
    funext j
    simp

theorem atSplit_point :
    B.localGroup d σ (B.basePoint d) = B.atSplit d σ root nr nb (twoSigns P) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (B.Local σ) (Fin 3)).ext
  intro i
  change (B.localGroup d σ (B.basePoint d)).val (Pi.basisFun (B.Local σ) (Fin 3) i) = _
  rw [local_point_basis]
  let δ := quaternionSplitting (B.localModel σ) root nr nb
  have adj := quaternion_adj (B.localModel σ) root nr nb
  let a : Fin 3 → Pˣ := ![1,-1,-1]
  split
  · subst i
    exact ((B.localModel σ).torus_fixes (localDiagonal d σ) δ adj a (i := 0) rfl).symm
  next h =>
    exact ((B.localModel σ).torus_negates (localDiagonal d σ) δ adj a
      (i := i) (by fin_cases i <;> first | rfl | contradiction)).symm

end
end ACSP.Hermitian.QuaternionModel
