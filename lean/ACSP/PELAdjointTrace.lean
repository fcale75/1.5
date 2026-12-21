import ACSP.PELPositiveForm

/-! # The scalar product on endomorphisms induced by a positive form -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open Module
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : LinearMap.BilinForm ℝ V)
variable (nd : q.Nondegenerate)
local notation "A" => Module.End ℝ V
local notation "tr" => LinearMap.trace ℝ V

open LinearMap.BilinForm

def leftAdj (nd : q.Nondegenerate) : (A) →ₗ[ℝ] (A) where
  toFun := q.leftAdjointOfNondegenerate nd
  map_add' X Y := by
    symm
    apply (isAdjointPair_iff_eq_of_nondegenerate q nd _ _).mp
    intro x y
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,
      isAdjointPairLeftAdjointOfNondegenerate q nd X x y,
      isAdjointPairLeftAdjointOfNondegenerate q nd Y x y]
  map_smul' r X := by
    symm
    apply (isAdjointPair_iff_eq_of_nondegenerate q nd _ _).mp
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,map_smul,
      isAdjointPairLeftAdjointOfNondegenerate q nd X x y]
    rfl

local notation "adq" => leftAdj q nd

theorem leftAdj_apply (X : A) (x y : V) : q (adq X x) y = q x (X y) :=
  isAdjointPairLeftAdjointOfNondegenerate q nd X x y

theorem leftAdj_mul (X Y : A) : adq (X * Y) = adq Y * adq X := by
  symm
  apply (isAdjointPair_iff_eq_of_nondegenerate q nd _ _).mp
  intro x y
  rw [Module.End.mul_apply,Module.End.mul_apply,leftAdj_apply,leftAdj_apply]

def operatorForm : LinearMap.BilinForm ℝ (A) :=
  LinearMap.mk₂ ℝ (fun X Y : A => tr (adq X * Y) + tr (adq Y * X))
    (by intros; simp only [map_add,add_mul,mul_add]; ring)
    (by intros; simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_add])
    (by intros; simp only [map_add,add_mul,mul_add]; ring)
    (by intros; simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_add])

theorem operatorForm_apply (X Y : A) :
    operatorForm q nd X Y = tr (adq X * Y) + tr (adq Y * X) := rfl

theorem operatorForm_symm : (operatorForm q nd).IsSymm := by
  constructor
  intro X Y
  rw [operatorForm_apply,operatorForm_apply,add_comm]

theorem operatorForm_pos (symm : q.IsSymm) (pos : ∀ x, x ≠ 0 → 0 < q x x)
    (X : A) (ne : X ≠ 0) : 0 < operatorForm q nd X X := by
  have h := trace_adjoint_positive q symm pos X (adq X) (leftAdj_apply q nd X) ne
  exact add_pos h h

end
end ACSP.Picard.Sim.PEL

