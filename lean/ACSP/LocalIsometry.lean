import ACSP.NormAxis

/-! # Coordinates and inverse on the local isometry group -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "e" => Pi.basisFun D I

def LocalIsometry : Type := (H).group
local notation "G" => LocalIsometry B d

namespace LocalIsometry

instance : Group G := inferInstanceAs (Group (H).group)

def model : G ≃* (H).group := MulEquiv.refl _

variable {B d}

def act (g : G) : V → V := (model B d g).val

omit [DecidableEq I] in
theorem act_mul (g h : G) (x : V) : act (g*h) x = act g (act h x) := rfl

omit [DecidableEq I] in
theorem act_one (x : V) : act (1 : G) x = x := rfl

omit [DecidableEq I] in
theorem act_inv (g : G) (x : V) : act g (act g⁻¹ x) = x := by
  rw [← act_mul,mul_inv_cancel,act_one]

def rows (g : G) : I → I → D := fun i => act g (e i)

def evaluate (m : I → I → D) : (I → D) →ₗ[D] (I → D) :=
  Fintype.linearCombination D m

omit [StarRing D] [DecidableEq I] in
theorem evaluate_apply (m : I → I → D) (x : V) (j : I) :
    evaluate m x j = ∑ i, x i * m i j := by
  simp only [evaluate,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [StarRing D] in
theorem evaluate_basis (m : I → I → D) (i : I) : evaluate m (e i) = m i := by
  simp [evaluate,Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply,ite_smul]

theorem evaluate_rows (g : G) (x : V) : evaluate (rows g) x = act g x := by
  have eq : evaluate (rows g) = (model B d g).val.toLinearMap := by
    apply (Pi.basisFun D I).ext
    intro i
    exact evaluate_basis _ _
  rw [eq]
  rfl

theorem rows_injective : Function.Injective (rows (B := B) (d := d)) := by
  intro g h eq
  apply (model B d).injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change act g x = act h x
  rw [← evaluate_rows,← evaluate_rows,eq]

theorem rows_mul (g h : G) (i j : I) :
    rows (g*h) i j = ∑ k, rows h i k * rows g k j := by
  rw [← evaluate_apply,evaluate_rows]
  rfl

variable (B d)

def adjoint (m : I → I → D) : I → I → D :=
  fun i j => (H).h (e i) (m j) * algebraMap K D ((d j)⁻¹ : Kˣ).val

theorem inverse (g : G) : rows g⁻¹ = adjoint B d (rows g) := by
  funext i j
  have h : (H).h (act g (act g⁻¹ (e i))) (act g (e j)) = (H).h (act g⁻¹ (e i)) (e j) :=
    (model B d g).property _ _
  rw [act_inv,pair_axis] at h
  change act g⁻¹ (e i) j = (H).h (e i) (act g (e j)) * _
  rw [h,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

theorem range_rows (m : I → I → D) :
    m ∈ Set.range (rows (B := B) (d := d)) ↔
      (∀ x, evaluate (adjoint B d m) (evaluate m x) = x) ∧
      (∀ x, evaluate m (evaluate (adjoint B d m) x) = x) ∧
      (∀ x y, (H).h (evaluate m x) (evaluate m y) = (H).h x y) := by
  constructor
  · rintro ⟨g,rfl⟩
    simp only [← inverse,evaluate_rows,← act_mul,inv_mul_cancel,mul_inv_cancel,act_one,implies_true,true_and]
    exact (model B d g).property
  rintro ⟨l,r,h⟩
  let a : (H).group :=
    ⟨{ toLinearMap := evaluate m, invFun := evaluate (adjoint B d m),
       left_inv := l, right_inv := r }, h⟩
  refine ⟨(model B d).symm a,?_⟩
  funext i
  rw [rows,act,(model B d).apply_symm_apply]
  exact evaluate_basis _ _

end LocalIsometry
end
end ACSP.Arithmetic
