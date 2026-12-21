import ACSP.TraceUnit

/-! # A perfect alternating form on a free plane in arbitrary integral coordinates -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix Module
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {O : Subring K}
local notation "V" => Fin 2 → K


def IntegralRow (O : Subring K) (x : Fin 2 → K) := ∀ i, x i ∈ O

structure PlaneForm (O : Subring K) where
  form : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K
  alt : ∀ x, form x x = 0
  perfect : ∀ x, (∀ y, IntegralRow O y → form x y ∈ O) ↔ IntegralRow O x

namespace PlaneForm
variable (A : PlaneForm O)
local notation "e₀" => (![1,0] : Fin 2 → K)
local notation "e₁" => (![0,1] : Fin 2 → K)

theorem skew (x y : V) : A.form y x = -A.form x y := by
  have h := A.alt (x+y)
  simp only [map_add,LinearMap.add_apply,A.alt,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem coordinates (x y : V) :
    A.form x y = A.form e₀ e₁ * (x 0*y 1 - x 1*y 0) := by
  have row (z : V) : z = z 0 • e₀ + z 1 • e₁ := by
    ext i
    fin_cases i <;> simp
  conv_lhs =>
    rw [row x,row y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    A.alt,A.skew e₀ e₁]
  ring

theorem factor (outside : ∃ a : K, a ∉ O) :
    ∃ u : Oˣ, ∀ x y : Fin 2 → K, A.form x y = u.val.val * (x 0*y 1 - x 1*y 0) := by
  let a := A.form e₀ e₁
  have z : IntegralRow O e₀ := by intro i; fin_cases i <;> simp
  have o : IntegralRow O e₁ := by intro i; fin_cases i <;> simp
  have h : a ∈ O := (A.perfect _).mpr z _ o
  have ne : a ≠ 0 := by
    intro eq
    obtain ⟨t,out⟩ := outside
    have r : IntegralRow O ![t,0] := by
      apply (A.perfect _).mp
      intro y _
      rw [A.coordinates,show A.form e₀ e₁ = 0 from eq,zero_mul]
      exact O.zero_mem
    exact out (r 0)
  have inv : IntegralRow O ![a⁻¹,0] := by
    apply (A.perfect _).mp
    intro y hy
    rw [A.coordinates]
    change a * (a⁻¹ * y 1 - 0 * y 0) ∈ O
    rw [zero_mul,sub_zero,mul_inv_cancel_left₀ ne]
    exact hy 1
  let u : Oˣ := ⟨⟨a,h⟩,⟨a⁻¹,inv 0⟩,Subtype.ext (mul_inv_cancel₀ ne),Subtype.ext (inv_mul_cancel₀ ne)⟩
  exact ⟨u,A.coordinates⟩

def pull (C : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K))
    (stable : ∀ x, IntegralRow O (C x) ↔ IntegralRow O x) : PlaneForm O where
  form := (A.form.comp C.toLinearMap).compl₂ C.toLinearMap
  alt x := A.alt (C x)
  perfect x := by
    rw [← stable x,← A.perfect]
    exact ⟨fun h y hy => by
      obtain ⟨z,rfl⟩ := C.surjective y
      exact h z ((stable z).mp hy),fun h y hy => h (C y) ((stable y).mpr hy)⟩

end PlaneForm


end
end ACSP.Arithmetic.HamiltonSplit

