import ACSP.HurwitzSplitOrder

/-! # Reduction of the integral matrices

In the original three quaternionic positions the pairs are
(a₁,b₃), (a₂,b₂), (a₃,b₁). The new order is (b,a).
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "M₂" => Matrix (Fin 2) (Fin 2) F
local notation "I₆" => Fin 3 ⊕ Fin 3
local notation "M₆" => Matrix I₆ I₆ F
local notation "M₀" => Matrix (Fin 3) (Fin 3) order

def pairedIndex : I₆ ≃ Fin 3 × Fin 2 where
  toFun := Sum.elim (fun i => (i.rev,1)) (fun i => (i,0))
  invFun v := if v.2 = 0 then .inr v.1 else .inl v.1.rev
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp

theorem integral_unique {x y : M₀} (h : order.subtype.mapMatrix x = order.subtype.mapMatrix y) :
    x = y := by
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun m : M => m i j) h

def integralPart (g : Linear) : M₀ :=
  Matrix.of (fun i j => ⟨mat g i j,g.property.1 i j⟩)

theorem forget_integralPart (g : Linear) : order.subtype.mapMatrix (integralPart g) = mat g := rfl

def integralRep : Linear →* M₀ where
  toFun := integralPart
  map_one' := by apply integral_unique; rw [forget_integralPart,mat_one,map_one]
  map_mul' x y := by
    apply integral_unique
    rw [forget_integralPart,mat_mul,map_mul,forget_integralPart,forget_integralPart]

namespace Splitting
variable (S : Splitting F)

def matrixMap : M₀ →+* M₆ :=
  (Matrix.reindexRingEquiv F pairedIndex.symm).toRingHom.comp
    ((Matrix.compRingEquiv (Fin 3) (Fin 2) F).toRingHom.comp S.reduce.mapMatrix)

def six : Linear →* M₆ := S.matrixMap.toMonoidHom.comp integralRep

theorem six_entry (g : Linear) (i j : I₆) :
    S.six g i j = S.image (digits (mat g (pairedIndex i).1 (pairedIndex j).1))
      (pairedIndex i).2 (pairedIndex j).2 := rfl

theorem six_sign {g : Linear} (hg : g ∈ signs) : S.six g = 1 ∨ S.six g = -1 := by
  change S.matrixMap (integralPart g) = 1 ∨ S.matrixMap (integralPart g) = -1
  rcases hg with h|h
  · left
    have eq : integralPart g = 1 := by
      apply integral_unique
      rw [forget_integralPart,h,map_one]
    rw [eq,map_one]
  right
  have eq : integralPart g = -1 := by
    apply integral_unique
    rw [forget_integralPart,h,map_neg,map_one]
  rw [eq,map_neg,map_one]

end Splitting

end
end ACSP.Hurwitz.Arithmetic
