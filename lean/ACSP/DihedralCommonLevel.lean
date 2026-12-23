import ACSP.DihedralConjugateColumns

/-! # The common level for the two pullbacks contains the level 2p subgroup -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
local notation "mapO" => (ι.inc.mapMatrix (m := Fin 3 ⊕ Fin m))

variable {t : O} {p : ℕ} (nb : ι.inc t ≠ 0) (mult : star (ι.inc t) * ι.inc t = (p : D))

theorem conjugate_level (g : A.levelTwo ι) (X : Matrix (J) (J) O)
    (deep : A.integralRep ι g = 1 + p • X + p • X) :
    A.conjugationBy nb mult g.val ∈ A.levelTwo ι := by
  let Y := Matrix.scalar (J) t * X * Matrix.scalar (J) (star t)
  let b := Matrix.scalar (J) (ι.inc t)
  have e : mapO Y * b = b * (p • mapO X) := by
    unfold Y b
    rw [map_mul,map_mul,map_scalar,map_scalar,ι.conj,Matrix.mul_assoc,← map_mul,mult,
      map_natCast,← (Nat.cast_commute p _).eq,← nsmul_eq_mul,Matrix.mul_smul]
  refine ⟨Y,?_⟩
  have h := A.conjugate_matrix nb mult g.val
  rw [← A.rep_map ι g,deep,map_add,map_add,map_one,map_nsmul] at h
  have z : A.matrixRep (A.conjugationBy nb mult g.val) * b =
      (1 + mapO Y + mapO Y) * b := by
    rw [add_mul,add_mul,e,one_mul]
    exact h.trans (by rw [mul_add,mul_add,mul_one])
  ext i j
  have h' := congrArg (fun M : Matrix (J) (J) D => M i j) z
  simp only [b,Matrix.scalar_apply,Matrix.mul_diagonal] at h'
  exact mul_right_cancel₀ nb h'

theorem common_integral (g h : A.levelTwo ι)
    (eq : h.val = A.conjugationBy nb mult g.val) :
    A.integralRep ι h * Matrix.scalar _ t = Matrix.scalar _ t * A.integralRep ι g := by
  apply map_injective ι
  rw [map_mul,map_mul,map_scalar,rep_map,rep_map,eq,A.conjugate_matrix nb mult]

end
end ACSP.Hermitian.Form.UnitPair.Frame
