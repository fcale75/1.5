import ACSP.SplitRegular

/-!
# A split regular trace character is nontrivial on the norm-one group

The two elementary nilpotents and a conjugate of one of them
detect every nonscalar matrix. Each of these tests has an exact
unipotent lift at every positive depth.
-/
namespace ACSP.Balls
open Sp.Line Matrix
noncomputable section
variable {F : Type} [Field F] {C : Matrix (Fin 2) (Fin 2) F}

theorem SplitRegular.nonscalar (reg : SplitRegular C) :
    C 0 1 ≠ 0 ∨ C 1 0 ≠ 0 ∨ C 0 0 ≠ C 1 1 := by
  by_contra! h
  obtain ⟨_,l,_,ne,V,det,eq⟩ := reg
  have sc : C = (C 0 0) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2,one_apply]
  have unit : IsUnit V := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have diag : (C 0 0) • (1 : Matrix (Fin 2) (Fin 2) F) = !![l,0;0,-l] := by
    apply unit.mul_right_inj.mp
    rw [Matrix.mul_smul,mul_one,← eq]
    exact (by simp : (C 0 0) • V = (C 0 0) • (1 : Matrix (Fin 2) (Fin 2) F) * V).trans
      (congrArg (· * V) sc).symm
  have a := congrArg (fun M => M 0 0) diag
  have b := congrArg (fun M => M 1 1) diag
  simp at a b
  exact ne (a.symm.trans b)

namespace OddPlace
variable {T k : Type} [Group T] [TopologicalSpace T] [Field k] {Δ : Subgroup T}
    (v : OddPlace T k Δ) {M : Matrix (Fin 2) (Fin 2) v.F}

theorem detected (reg : SplitRegular M) (m : ℕ) :
    ∃ X g, v.Level m X g ∧ v.ψ ((M * X.map v.red).trace) ≠ 1 := by
  obtain ⟨x,hx⟩ := v.nt
  let a := v.π.val^(2*m+1)
  by_cases h : M 0 1 ≠ 0
  · obtain ⟨u,hu⟩ := v.onto (x / M 0 1)
    refine ⟨!![0,0;u,0],nOpp (a*u.val),?_,?_⟩
    · unfold Level
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a,nOpp,one_apply]
    · simpa [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hu,mul_div_cancel₀ _ h] using! hx
  have h01 := not_not.mp h
  by_cases h : M 1 0 ≠ 0
  · obtain ⟨u,hu⟩ := v.onto (x / M 1 0)
    refine ⟨!![0,u;0,0],n (a*u.val),?_,?_⟩
    · unfold Level
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a,n,one_apply]
    · simpa [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hu,mul_div_cancel₀ _ h] using! hx
  have h10 := not_not.mp h
  have diff := (reg.nonscalar.resolve_left (not_not.mpr h01)).resolve_left (not_not.mpr h10)
  have nz : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr diff
  obtain ⟨u,hu⟩ := v.onto (x / (M 0 0 - M 1 1))
  let y := a*u.val
  let g : SL v.P := ⟨!![1+y,-y;y,1-y],by simp [det_fin_two]; ring⟩
  refine ⟨!![u,-u;u,-u],g,?_,?_⟩
  · unfold Level
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g,y,a,one_apply,sub_eq_add_neg]
  · have eq : (M * (!![u,-u;u,-u]).map v.red).trace = x := by
      simp [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,h01,h10]
      rw [← sub_eq_add_neg,← sub_mul,hu,mul_div_cancel₀ _ nz]
    rwa [eq]

end OddPlace
end
end ACSP.Balls
