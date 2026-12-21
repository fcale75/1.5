import ACSP.ClassMassMean
import ACSP.PadicComplexIso

/-! # The invariant pairing on the space of smooth functions -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

namespace ClassData
variable (D : ClassData Γ)
open scoped ComplexConjugate
variable (e : K ≃+* ℂ)

def product (x y : A → K) : A → K :=
  fun a => x a * e.symm (conj (e (y a)))

omit [CharZero K] [IsTopologicalGroup A] in
theorem product_mem {x y : A → K} (hx : x ∈ forms Γ K) (hy : y ∈ forms Γ K) :
    product e x y ∈ forms Γ K := by
  refine ⟨fun γ h a => by rw [product,hx.1 γ h,hy.1 γ h]; rfl,?_⟩
  exact (hx.2.prodMk hy.2).comp (fun p => product e p.1 p.2)

def innerValue (x y : A → K) := D.mean K (product e x y)

theorem innerValue_add (x y z : A → K) :
    D.innerValue e (x+y) z = D.innerValue e x z + D.innerValue e y z := by
  unfold innerValue
  rw [← map_add]
  exact congrArg _ (funext fun i => add_mul _ _ _)

theorem innerValue_smul (a : K) (x y : A → K) :
    D.innerValue e (a • x) y = a • D.innerValue e x y := by
  unfold innerValue
  rw [← map_smul]
  exact congrArg _ (funext fun i => mul_assoc _ _ _)

theorem innerValue_add_right (x y z : A → K) :
    D.innerValue e x (y+z) = D.innerValue e x y + D.innerValue e x z := by
  unfold innerValue
  rw [← map_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [product,Pi.add_apply,map_add,mul_add]

theorem innerValue_smul_right (c : K) (x y : A → K) :
    D.innerValue e x (c • y) = e.symm (conj (e c)) • D.innerValue e x y := by
  unfold innerValue
  rw [← map_smul]
  refine congrArg _ (funext fun i => ?_)
  simp only [product,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem innerValue_translate (g : A) {x y : A → K} (hx : x ∈ forms Γ K) (hy : y ∈ forms Γ K) :
    D.innerValue e (R g x) (R g y) = D.innerValue e x y :=
  D.mean_translate g (product_mem e hx hy)

end ClassData

end
end ACSP.ClassSet

