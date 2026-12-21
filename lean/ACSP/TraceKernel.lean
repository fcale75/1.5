import ACSP.SplitRankTransfer
import ACSP.Depth

/-!
# Characters on principal subgroups of SL₂

On matrices 1 + qX the product law adds an error qXY in the coordinate X.
For q small the character is trivial on this error, uniformly on integral
matrices. Inversion negates the off-diagonal entries of X.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P} {ψ : P → kˣ} {a b q s : P}

def integralRing (O : Subring P) : Subring (Binary P) := O.subtype.mapMatrix.range

theorem mem_integralRing {X : Binary P} : X ∈ integralRing O ↔ ∀ i j, X i j ∈ O := by
  constructor
  · rintro ⟨M,rfl⟩ i j
    exact (M i j).property
  · intro h
    exact ⟨Matrix.of fun i j => (⟨X i j,h i j⟩ : O),rfl⟩

theorem integral_smul {X : Binary P} (hq : q ∈ O) (hx : X ∈ integralRing O) :
    q • X ∈ integralRing O :=
  mem_integralRing.mpr fun i j => O.mul_mem hq (mem_integralRing.mp hx i j)

theorem compact_ring [TopologicalSpace P] (O : Subring P) [CompactSpace O] :
    IsCompact (integralRing O : Set (Binary P)) := by
  have c : Continuous (O.subtype.mapMatrix : Binary O →+* Binary P) :=
    continuous_id.matrix_map continuous_subtype_val
  let : CompactSpace (Binary O) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → O))
  exact isCompact_range c

structure Level (O : Subring P) (ψ : P → kˣ) (a b q s : P) : Prop where
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  int : q ∈ O
  error : ∀ X ∈ integralRing O, ∀ Y ∈ integralRing O, ψ (s * (q * trace (dual a b * (X * Y)))) = 1

namespace Level
variable (D : Level O ψ a b q s)
include D

theorem zero : ψ 0 = 1 := by
  apply mul_left_cancel (a := ψ 0)
  rw [← D.add,add_zero,mul_one]

theorem mul {g h : SL P} {x y : k}
    (hg : Value ψ (integralRing O) q s (dual a b) g x)
    (hh : Value ψ (integralRing O) q s (dual a b) h y) :
    Value ψ (integralRing O) q s (dual a b) (g*h) (x*y) := by
  obtain ⟨X,hX,gX,rfl⟩ := hg
  obtain ⟨Y,hY,hY',rfl⟩ := hh
  refine ⟨X + Y + q • (X * Y), (integralRing O).add_mem ((integralRing O).add_mem hX hY)
    (integral_smul D.int ((integralRing O).mul_mem hX hY)), ?_, ?_⟩
  · change g.val * h.val = _
    rw [gX,hY',Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_add]
    abel
  · rw [Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_add,trace_smul,
      smul_eq_mul,mul_add,mul_add,D.add,D.add,D.error X hX Y hY,mul_one,Units.val_mul]

theorem inv {g : SL P} {x : k}
    (hg : Value ψ (integralRing O) q s (dual a b) g x) :
    Value ψ (integralRing O) q s (dual a b) g⁻¹ x⁻¹ := by
  obtain ⟨X,hX,gX,rfl⟩ := hg
  refine ⟨X.adjugate,mem_integralRing.mpr ?_,?_,?_⟩
  · intro i j
    have h := mem_integralRing.mp hX
    rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> first | exact h _ _ | exact O.neg_mem (h _ _)
  · change g.val.adjugate = _
    rw [gX,adjugate_fin_two,adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have neg (z : P) : ψ (-z) = (ψ z)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      rw [← D.add,add_neg_cancel,D.zero]
    have e : trace (dual a b * X.adjugate) = -trace (dual a b * X) := by
      simp [dual,adjugate_fin_two,trace,vecMul,dotProduct,Fin.sum_univ_two]
      ring
    rw [e,mul_neg,neg,Units.val_inv_eq_inv_val]

def kernel : Subgroup (SL P) where
  carrier := {g | Value ψ (integralRing O) q s (dual a b) g 1}
  one_mem' := ⟨0,(integralRing O).zero_mem,by simp,by simp [D.zero]⟩
  mul_mem' := fun hg hh => by simpa only [one_mul] using! D.mul hg hh
  inv_mem' := fun hg => by simpa only [inv_one] using! D.inv hg

end Level

end
end ACSP.Sp.Line
