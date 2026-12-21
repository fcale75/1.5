import ACSP.PlaneIsometries
import ACSP.LocalSteps

/-! # Rational plane isometries as row matrices -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}
local notation "ι" => algebraMap F D
local notation "L" => B.hermitian ![d,1]
local notation "G" => isom d.val D

theorem gram_pair (x y : Fin 2 → D) :
    (L).h x y = (x ᵥ* gram d.val) ⬝ᵥ star y := by
  have eq : gram d.val = diagonal (fun i => ι (![d,1] i).val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gram,diag]
  simp only [eq,hermitian,dotProduct,vecMul_diagonal,Pi.star_apply]

theorem change_pairing {a : F} {X : Mat D} (h : Mult d.val a X) (x y : Fin 2 → D) :
    (L).h (x ᵥ* X) (y ᵥ* X) = a • (L).h x y := by
  unfold Mult at h
  rw [gram_pair,gram_pair,star_vecMul,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,← Matrix.mul_assoc,h,
    vecMul_smul,smul_dotProduct]

def inverseRows (X : (Mat D)ˣ) : (Fin 2 → D) ≃ₗ[D] (Fin 2 → D) where
  toFun x := x ᵥ* X.inv
  invFun x := x ᵥ* X.val
  map_add' := add_vecMul _
  map_smul' a x := smul_vecMul a x _
  left_inv x := by dsimp only; rw [vecMul_vecMul,X.inv_val,vecMul_one]
  right_inv x := by dsimp only; rw [vecMul_vecMul,X.val_inv,vecMul_one]

def rows (d : Fˣ) : isom d.val D →* (B.hermitian ![d,1]).group where
  toFun g := ⟨inverseRows g.val,fun x y => by
    have a : Mult d.val 1 g.val.inv := (g⁻¹).property
    exact (change_pairing B a x y).trans (one_smul _ _)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x => vecMul_one x
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x => (vecMul_vecMul x h.val.inv g.val.inv).symm

omit [StarRing D] in
theorem row_of_map (f : (Fin 2 → D) →ₗ[D] (Fin 2 → D)) (x : Fin 2 → D) :
    x ᵥ* LinearMap.toMatrixRight' f = f x :=
  LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply f) x

theorem rows_onto : Function.Surjective (rows B d) := by
  intro g
  let M := LinearMap.toMatrixRight' g.val.toLinearMap
  let N := LinearMap.toMatrixRight' g.val.symm.toLinearMap
  have pair (x y : Fin 2 → D) : (x ᵥ* (M * gram d.val * Mᴴ)) ⬝ᵥ star y =
      (x ᵥ* gram d.val) ⬝ᵥ star y := by
    have h := g.property x y
    rw [gram_pair,gram_pair] at h
    rw [← vecMul_vecMul,← dotProduct_mulVec,← star_vecMul,← vecMul_vecMul]
    unfold M
    rw [row_of_map,row_of_map]
    exact h
  have m : Mult d.val 1 M := by
    unfold Mult
    rw [one_smul]
    ext i j
    have e := pair (Pi.single i 1) (Pi.single j 1)
    simpa using e
  have left : M*N = 1 := by
    apply vecMul_injective
    funext x
    change x ᵥ* (M*N) = x ᵥ* (1 : Mat D)
    rw [← vecMul_vecMul,vecMul_one]
    unfold M N
    rw [row_of_map,row_of_map]
    exact g.val.symm_apply_apply _
  have right : N*M = 1 := by
    apply vecMul_injective
    funext x
    change x ᵥ* (N*M) = x ᵥ* (1 : Mat D)
    rw [← vecMul_vecMul,vecMul_one]
    unfold M N
    rw [row_of_map,row_of_map]
    exact g.val.apply_symm_apply _
  let z : G := ⟨⟨M,N,left,right⟩,m⟩
  refine ⟨z⁻¹,Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
  exact row_of_map g.val.toLinearMap x

theorem rows_injective : Function.Injective (rows B d) := by
  intro g h e
  apply Subtype.ext
  apply inv_injective
  apply Units.ext
  apply vecMul_injective
  funext x
  exact LinearEquiv.congr_fun (congrArg Subtype.val e) x


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
