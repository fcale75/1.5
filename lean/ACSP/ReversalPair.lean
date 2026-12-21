import ACSP.ReversalNorms

/-! # An orthogonal pair with prescribed lengths and reversing coefficients -/
namespace ACSP.Hermitian.Reversal
open QuaternionModel
noncomputable section
variable {F D V : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V} (B : QuaternionModel F D)
    {e f : V} {u : D} {k l : F} (X : Coefficients u k)
local notation "ι" => algebraMap F D

def Coefficients.left (e f : V) := X.a • e + X.b • f
def Coefficients.right (e f : V) := (-(ι k * X.c)) • e + X.d • f

variable (le : H.h e e = algebraMap F D l) (lf : H.h f f = algebraMap F D k * algebraMap F D l) (off : H.h e f = 0)
include le lf off

theorem mixed (a b c d : D) :
    H.h (a • e + b • f) (c • e + d • f) =
      (a*star c + ι k * (b*star d)) * ι l := by
  have fe : H.h f e = 0 := by rw [H.symm,off,star_zero]
  simp only [H.add,H.add_right,H.mul,H.mul_right,le,lf,off,fe,mul_zero,
    zero_mul,add_zero,zero_add]
  rw [Algebra.commutes l (star c),mul_assoc (ι k) (ι l),Algebra.commutes l (star d),
    ← mul_assoc b,← Algebra.commutes k b,add_mul]
  simp only [mul_assoc]

include B in
theorem lengths :
    H.h (X.left e f) (X.left e f) = ι l ∧
    H.h (X.right e f) (X.right e f) = ι k * ι l ∧
    H.h (X.left e f) (X.right e f) = 0 := by
  unfold Coefficients.left Coefficients.right
  rw [mixed le lf off,mixed le lf off,mixed le lf off,X.norm,one_mul]
  refine ⟨rfl,?_,?_⟩
  · have v : ι k * X.c * star (ι k * X.c) + ι k * (X.d * star X.d) = ι k := by
      rw [star_mul,B.star_scalar,mul_assoc (ι k) X.c,← mul_assoc X.c,← Algebra.commutes k,
        ← mul_add,add_comm _ (X.d * star X.d),X.norm',mul_one]
    rw [star_neg,neg_mul_neg,v]
  rw [star_neg,star_mul,B.star_scalar,mul_neg,← mul_assoc,X.cross,← Algebra.commutes k,
    neg_add_cancel,zero_mul]

end
end ACSP.Hermitian.Reversal
