import ACSP.DihedralCommonLevel

/-! # The chosen isogeny and its rational conjugation action -/
namespace ACSP.Hermitian.Orders
open Module Submodule
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D]

open Form.UnitPair.Frame NumberField IsDedekindDomain
variable {r : ℕ}
namespace AuxiliaryOrder
variable (A : AuxiliaryOrder D r)
open Matrix
open scoped Matrix.Module
variable {V : Type} [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (F : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "ι" => inclusion A.S

theorem multiplier : star ((inclusion A.S).inc A.b) * ((inclusion A.S).inc A.b) = (A.p : D) := by
  rw [← (ι).conj,← map_mul,A.norm,map_natCast]

variable [CharZero D]

theorem nonzero : ((inclusion A.S).inc A.b) ≠ 0 := by
  intro e
  have h := A.multiplier
  rw [e,mul_zero] at h
  exact Nat.cast_ne_zero.mpr A.prime.ne_zero h.symm

def conjugate : H.group ≃* H.group := F.conjugationBy A.nonzero A.multiplier

def common : Subgroup (F.levelTwo (inclusion A.S)) :=
  (F.levelTwo (ι)).comap ((A.conjugate F).toMonoidHom.comp (F.levelTwo (ι)).subtype)

theorem deep_mem (g : F.levelTwo (ι)) (X : Matrix (J) (J) A.S)
    (depth : F.integralRep (ι) g = 1 + A.p • X + A.p • X) :
    g ∈ A.common F :=
  F.conjugate_level (ι) A.nonzero A.multiplier g X depth

def other : A.common F →* F.levelTwo (ι) where
  toFun g := ⟨A.conjugate F g.val.val,g.property⟩
  map_one' := Subtype.ext (map_one (A.conjugate F))
  map_mul' g h := Subtype.ext (map_mul (A.conjugate F) g.val.val h.val.val)

theorem commute_matrix (g : A.common F) :
    F.integralRep (ι) (A.other F g) * Matrix.scalar _ A.b =
      Matrix.scalar _ A.b * F.integralRep (ι) g.val :=
  F.common_integral (ι) A.nonzero A.multiplier g.val (A.other F g) rfl

theorem commute_points {T : Type} [AddCommGroup T] [Module A.S T]
    (g : A.common F) (x : (J) → T) :
    F.productAction (ι) T (A.other F g) (A.b • x) =
      A.b • F.productAction (ι) T g.val x := by
  rw [product_action,product_action,← Matrix.Module.scalar_smul,
    ← Matrix.Module.scalar_smul,← mul_smul,← mul_smul,A.commute_matrix]

end AuxiliaryOrder
end
end ACSP.Hermitian.Orders
