import ACSP.DihedralTraceNorm
import ACSP.FrameSignature

/-! # Choosing the negative line and splitting off its quaternionic coefficient -/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
open QuaternionModel Isotropic
variable {V : Type} [AddCommGroup V] [Module E V] {H : Form E V}
    [IsTotallyReal F] {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a)

include sig B in
omit [IsTotallyReal F] [NumberField F] in
theorem scale_axis {c : F} (ne : c ≠ 0) : Signature H σ (e₀ c • u) (a*c^2) := by
  refine ⟨?_,?_,?_,sig.2.2.2⟩
  · rw [H.mul,H.mul_right,sig.1,B.star_scalar,← map_mul,← map_mul]
    congr 1
    ring
  · rw [map_mul,map_pow]
    exact mul_neg_of_neg_of_pos sig.2.1 (sq_pos_of_ne_zero ((map_ne_zero σ).mpr ne))
  intro x nx orth
  rw [H.mul_right,B.star_scalar] at orth
  exact sig.2.2.1 x nx ((mul_eq_zero.mp orth).resolve_right ((map_ne_zero _).mpr ne))

include sig B in
theorem choose_axis : ∃ (v : V) (b : F), Signature H σ v b ∧ T b < 0 := by
  obtain ⟨c,hc,t⟩ := negative_multiple sig.2.1
  exact ⟨_,_,scale_axis B sig hc,t⟩

include sig in
omit [IsTotallyReal F] [NumberField F] in
theorem decompose_axis (x : V) :
    ∃ (y : V) (q : E), x = y + q • u ∧ H.h y u = 0 ∧ H.h x u = e₀ a * q := by
  let q := H.h x u * (e₀ a)⁻¹
  have cross : q * e₀ a = H.h x u := by
    unfold q
    rw [mul_assoc,inv_mul_cancel₀ ((map_ne_zero _).mpr sig.nonzero),mul_one]
  refine ⟨x - q • u,q,(sub_add_cancel _ _).symm,?_,?_⟩
  · rw [H.sub_left,H.mul,sig.1,cross,sub_self]
  rw [Algebra.commutes,cross]

include sig B in
omit [IsTotallyReal F] [NumberField F] in
theorem axis_length {y : V} {c : F} (orth : H.h y u = 0)
    (yy : H.h y y = e₀ c) (q : E) :
    H.h (y + q • u) (y + q • u) = e₀ (c + a * B.nrd q) := by
  rw [H.add,H.add_right,H.add_right,H.mul_right,orth,zero_mul,add_zero,
    H.mul,H.symm y u,orth,star_zero,mul_zero,zero_add,H.mul_right,H.mul,sig.1,
    ← Algebra.commutes a q,mul_assoc,← B.nrd_scalar,yy,map_add,map_mul]

end
end ACSP.Hermitian.Trace
