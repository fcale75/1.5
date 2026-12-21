import ACSP.SemilinearIsometry
import ACSP.PlaneRows
import ACSP.ExtendSpecial

/-!
# The column action after extension of scalars

Reverse the three coordinates and apply the identification of the
completed quaternion algebra with the local subalgebra. On matrices
the resulting change of groups extends each entry separately.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {F D L E : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Field L] [Ring E] [StarRing E] [Algebra L E]
    {B : QuaternionModel F D} {τ : F →+* L}
    {A : QuaternionModel L E} {d : Fˣ} {c : Lˣ}

structure ColumnChange (B : QuaternionModel F D) (τ : F →+* L)
    (E : Type) [Ring E] [StarRing E] [Algebra L E] where
  e : B.Local τ ≃ₐ[L] E
  conj : ∀ x, e (star x) = star (e x)

namespace ColumnChange
variable (j : ColumnChange B τ E)

def move : Col (B.Local τ) ≃+ Col E where
  toFun x := ![j.e (x 2),j.e (x 1),j.e (x 0)]
  invFun y := ![j.e.symm (y 2),j.e.symm (y 1),j.e.symm (y 0)]
  map_add' x y := by funext i; fin_cases i <;> simp
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp

def semilinear (A : QuaternionModel L E) (dc : τ d.val = c.val) :
    Form.Semilinear ((B.localModel τ).hermitian (localDiagonal (rowWeights d) τ))
      (A.hermitian (weights c)) where
  scalar := j.e.toRingEquiv
  move := j.move
  mul a x := by funext i; fin_cases i <;> simp [move]
  pair x y := by
    simp [hermitian,Fin.sum_univ_three,move,localDiagonal,rowWeights,weights,j.conj,dc]
    rw [show j.e (↑c.val : B.Local τ) = algebraMap L E c.val from j.e.commutes c.val]
    abel

def columns (A : QuaternionModel L E) (dc : τ d.val = c.val) :
    ((B.localModel τ).hermitian (localDiagonal (rowWeights d) τ)).group ≃*
      isometries (gram (D := E) c.val) :=
  (j.semilinear A dc).equiv.trans (rowEquiv A c).symm

theorem apply_columns (A : QuaternionModel L E) (dc : τ d.val = c.val)
    (g : ((B.localModel τ).hermitian (localDiagonal (rowWeights d) τ)).group)
    (x : Col (B.Local τ)) :
    rowAction (j.columns A dc g).val (j.move x) = j.move (g.val x) := by
  have h : rowEquiv A c (j.columns A dc g) = (j.semilinear A dc).equiv g :=
    (rowEquiv A c).apply_symm_apply _
  change (rowEquiv A c (j.columns A dc g)).val (j.move x) = _
  rw [h]
  exact (j.semilinear A dc).send_apply _ _

def entry : D →+* E := j.e.toRingEquiv.toRingHom.comp (B.toLocal τ)

theorem entry_conj (x : D) : j.entry (star x) = star (j.entry x) := by
  change j.e (B.toLocal τ (star x)) = star (j.e (B.toLocal τ x))
  rw [B.local_star,j.conj]

theorem move_rational (x : Col D) :
    j.move (B.toLocal τ ∘ x) = j.entry ∘ reverseRows D x := by
  funext i
  fin_cases i <;> rfl

theorem rational (A : QuaternionModel L E) (dc : τ d.val = c.val)
    (g : (B.hermitian (rowWeights d)).group) (x : Col D) :
    rowAction (j.columns A dc (B.localGroup (rowWeights d) τ g)).val (j.entry ∘ x) =
      j.entry ∘ rowAction (columnEquiv B d g).val x := by
  obtain ⟨y,rfl⟩ := (reverseRows D).surjective x
  rw [← j.move_rational,j.apply_columns,localGroup,extendGroup_point,j.move_rational,
    columnEquiv_apply]

theorem entries (A : QuaternionModel L E) (dc : τ d.val = c.val)
    (g : isometries (gram (D := D) d.val)) (i k : Fin 3) :
    (j.columns A dc (B.localGroup (rowWeights d) τ
      ((columnEquiv B d).symm g))).val.val i k = j.entry (g.val.val i k) := by
  have eq := j.rational A dc ((columnEquiv B d).symm g) (Pi.single k 1)
  rw [MulEquiv.apply_symm_apply] at eq
  have unit : j.entry ∘ Pi.single k 1 = Pi.single k 1 := by
    simpa only [Pi.basisFun_apply] using basis_map j.entry k
  rw [unit] at eq
  have h := congrFun eq i
  simp only [rowAction,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,single_one_vecMul,Function.comp_apply] at h
  change star ((j.columns A dc (B.localGroup (rowWeights d) τ
    ((columnEquiv B d).symm g))).val.val i k) = j.entry (star (g.val.val i k)) at h
  rw [j.entry_conj] at h
  exact star_injective h

end ColumnChange
end
end ACSP.Cayley.Double
