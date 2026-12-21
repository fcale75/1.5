import ACSP.WeilRootCohomology

/-! # Each ordered pair of distinct coordinates gives a dual root -/
namespace ACSP.Picard.Sim
open LocalInertia CategoryTheory
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]

open scoped Classical
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

open Matrix
theorem ratio_dualRoot [Infinite k] (i : I) {r j : Fin 3} (ne : r ≠ j) :
    DualRoot (ratio (k := k) i r j) := by
  let X := fun (l : I) (a b : Fin 3) => if l = i ∧ a = r ∧ b = j then (1:k) else 0
  let Y (l : I) : Matrix (Fin 3) (Fin 3) k := Matrix.of (X l)
  refine ⟨?_,0,Y,?_,?_⟩
  · obtain ⟨u,hu⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
    simp at hu
    let d : Torus k I := (1,fun _ a => if a = r then Units.mk0 u hu.1 else 1)
    intro h
    have he := DFunLike.congr_fun h d
    change d.2 i r / d.2 i j = (1:kˣ) at he
    simp [d,ne.symm] at he
    exact hu.2 (congrArg Units.val he)
  · intro z
    have h : Y i r j = 0 :=
      congrArg (fun v : k × (I → Matrix (Fin 3) (Fin 3) k) => v.2 i r j) z
    simp [Y,X] at h
  · intro d
    refine Prod.ext (by simp) (funext fun l => Matrix.ext fun a b => ?_)
    change ((diagGL (d.2 l)).val * Y l * ((diagGL (d.2 l))⁻¹).val) a b =
      ((d.2 i r / d.2 i j : kˣ) : k) * Y l a b
    rw [← map_inv,diagGL_val,diagGL_val,mul_diagonal,diagonal_mul,
      Pi.inv_apply,Units.val_div_eq_div_val,Units.val_inv_eq_inv_val]
    by_cases e : l = i ∧ a = r ∧ b = j
    · obtain ⟨rfl,rfl,rfl⟩ := e
      simp [Y,X,div_eq_mul_inv]
    simp [Y,X,e]

end
end ACSP.Picard.Sim
