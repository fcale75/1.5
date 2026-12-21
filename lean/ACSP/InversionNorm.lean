import ACSP.FirstBundle

/-! # The norm of a section under inversion
Identify N⁴ with N² ⊗ [-1]*N². In these coordinates inversion just
exchanges the two factors. No averaging in characteristic two is needed. -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)

abbrev Half := D.functions.sections (D.N * D.N)

theorem regular_inversion : D.functions.RegularMap D.functions Neg.neg :=
  D.regular_neg

def inverted (u : D.Half) :
    D.functions.sections (pullFrame (D.N * D.N) Neg.neg) :=
  ⟨fun x => u.val (-x),fun x => D.regular_inversion x _ (u.property (-x))⟩

def change : X → kˣ :=
  Classical.choose (D.functions.same_mul D.symmetric D.symmetric)

theorem change_regular :
    D.functions.RegularChange (pullFrame (D.N * D.N) Neg.neg) (D.N * D.N) D.change :=
  Classical.choose_spec (D.functions.same_mul D.symmetric D.symmetric)

def pair (u v : D.Half) : D.Y :=
  D.functions.tensor u (D.change_regular.linear (D.inverted v))

theorem pair_apply (u v : D.Half) (x : X) :
    (D.pair u v).val x = u.val x * ((D.change x).val * v.val (-x)) := rfl

theorem norm_normalized (u : D.Half) (hu : u.val 0 ≠ 0) :
    ∃ v : D.Half, (D.pair u v).val 0 = 1 ∧ D.pair v u = D.pair u v := by
  let a := ((D.pair u u).val 0)⁻¹
  have hn : (D.pair u u).val 0 ≠ 0 := by
    rw [pair_apply,neg_zero]
    exact mul_ne_zero hu (mul_ne_zero (D.change 0).ne_zero hu)
  refine ⟨a • u,?_,?_⟩
  · have eq : (D.pair u (a • u)).val 0 = a * (D.pair u u).val 0 := by
      simp only [pair_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact inv_mul_cancel₀ hn
  · apply Subtype.ext
    funext x
    simp only [pair_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    ring

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
