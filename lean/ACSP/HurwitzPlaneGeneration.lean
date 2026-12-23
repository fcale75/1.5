import ACSP.HurwitzPlaneElements

/-! # Generation of each factor and absence of binary characters -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

open Inflation

theorem generate (two : (2:F) ≠ 0) :
    Submonoid.closure (insert (w F) (Set.range n)) = ⊤ := by
  let U := Submonoid.closure (insert (w F) (Set.range n))
  have hw : w F ∈ U := Submonoid.subset_closure (Set.mem_insert _ _)
  have hn (t : F) : n t ∈ U := Submonoid.subset_closure (Or.inr ⟨t,rfl⟩)
  apply top_unique
  intro g _
  refine Matrix.SL2.transvection_induction (fun x => x ∈ U) ?_ (fun _ _ => U.mul_mem) g
  intro i j h c
  have eq : 2*(c/2) = c := mul_div_cancel₀ c two
  fin_cases i
  · obtain rfl : j = 1 := by fin_cases j <;> tauto
    exact (show n (c/2) = Matrix.SpecialLinearGroup.transvection zero_ne_one c by
      unfold n; rw [eq]) ▸ hn (c/2)
  obtain rfl : j = 0 := by fin_cases j <;> tauto
  rw [← eq,← w_lower]
  exact U.mul_mem (U.mul_mem (U.mul_mem (U.mul_mem hw (hn _)) hw) hw) hw

theorem no_add [CharP k 2] (two : (2:F) ≠ 0) : NoAdd L k := by
  intro f h g
  refine Matrix.SL2.transvection_induction (fun x => f x = 0) ?_ ?_ g
  · intro i j hij c
    have e := h (Matrix.SpecialLinearGroup.transvection hij (c/2))
      (Matrix.SpecialLinearGroup.transvection hij (c/2))
    rw [← Matrix.SpecialLinearGroup.transvection_add,← two_mul,mul_div_cancel₀ _ two,
      CharTwo.add_self_eq_zero] at e
    exact e
  intro a b ha hb
  rw [h,ha,hb,zero_add]

theorem no_prod {A B : Type} [Group A] [Group B] (a : NoAdd A k) (b : NoAdd B k) :
    NoAdd (A × B) k := by
  rintro f h ⟨x,y⟩
  have e := h (x,1) (1,y)
  have u := a (fun z => f (z,1)) (fun s t => by simpa using h (s,1) (t,1)) x
  have v := b (fun z => f (1,z)) (fun s t => by simpa using h (1,s) (1,t)) y
  simpa [u,v] using e

end
end ACSP.Hurwitz.FiniteModel.Blocks
