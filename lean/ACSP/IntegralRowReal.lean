import ACSP.IntegralRowLevel
import ACSP.RealIsometries
import ACSP.RealTraceMatrix
import ACSP.ShortGenerators

/-! # Real coordinates induced by an integral basis -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index SmallVector
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
local notation "σ" => real (integralBasis F)
abbrev space := ∀ s : J, I → B.Local (σ s)
local notation "V" => space B I
local notation "u" => embed B I

open Matrix
open scoped Matrix Classical

variable (F) in
def transform :
    (J → ℝ) ≃ₗ[ℝ] (J → ℝ) :=
  (Matrix.toLin' (coordinates (integralBasis F))).equivOfDetNeZero (by
    rw [LinearMap.det_toLin']
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (coordinates_unit _)).ne_zero)

theorem transform_integer (z : J → ℤ) (s : J) :
    transform F (fun j => (z j : ℝ)) s = σ s (entry (F := F) z) := by
  let a := (R).equivFun.symm z
  have eq (j) : (integralBasis F).repr (entry (F := F) z) j = (z j : ℚ) := by
    have h : (R).repr a j = z j := congrFun ((R).equivFun.apply_symm_apply z) j
    exact (integralBasis_repr_apply F a j).trans (by rw [h,eq_intCast])
  change ((coordinates (integralBasis F)) *ᵥ (fun j => (z j : ℝ))) s = _
  conv_rhs => rw [← (integralBasis F).sum_repr (entry (F := F) z),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def,eq,eq_ratCast,map_mul,map_ratCast,Rat.cast_intCast,mul_comm]
  rfl

def changeBasis : (T → ℝ) ≃ₗ[ℝ] V where
  toFun z s i := (B.localModel (σ s)).vector fun k =>
    transform F (fun j => z (i,k,j)) s
  invFun x p := (transform F).symm (fun s =>
    (B.localModel (σ s)).vector.symm (x s p.1) p.2.1) p.2.2
  left_inv z := by
    funext ⟨i,k,j⟩
    simp only [LinearEquiv.symm_apply_apply]
  right_inv x := by
    funext s i
    apply (B.localModel (σ s)).vector.symm.injective
    funext k
    rw [LinearEquiv.symm_apply_apply]
    exact congrFun ((transform F).apply_symm_apply
      (fun r => (B.localModel (σ r)).vector.symm (x r i) k)) s
  map_add' x y := by
    funext s i
    rw [Pi.add_apply,Pi.add_apply,← map_add]
    apply congrArg (B.localModel (σ s)).vector
    funext k
    exact congrFun (map_add (transform F) (fun j => x (i,k,j)) (fun j => y (i,k,j))) s
  map_smul' r x := by
    funext s i
    rw [RingHom.id_apply,Pi.smul_apply,Pi.smul_apply,← map_smul]
    apply congrArg (B.localModel (σ s)).vector
    funext k
    exact congrFun (map_smul (transform F) r (fun j => x (i,k,j))) s

theorem change_integer (z : T → ℤ) (s : J) :
    changeBasis B I (fun p => (z p : ℝ)) s = B.toLocal (σ s) ∘ u z := by
  funext i
  change (B.localModel (σ s)).vector (fun k => transform F (fun j => (z (i,k,j) : ℝ)) s) =
    B.toLocal (σ s) (B.vector (fun k => entry (F := F) (fun j => z (i,k,j))))
  rw [local_vector]
  exact congrArg _ (funext fun k => transform_integer (fun j => z (i,k,j)) s)

end
end ACSP.Arithmetic.IntegralRows
