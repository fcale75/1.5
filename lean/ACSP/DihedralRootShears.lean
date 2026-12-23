import ACSP.DihedralLongRoot
import ACSP.LocalSymplecticBound

/-! # Both elementary shears belong to the copy of SL₂ on a pair -/
namespace ACSP.Sp.ActsOnPair
open Matrix RankOne
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {i : I}
    {f : SpecialLinearGroup (Fin 2) K →* GroupSp I K} (h : ActsOnPair i f)

include h in
theorem inj : Function.Injective f := by
  intro g k e
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro l
  let t : Fin 2 → K := Pi.single l (1 : K)
  let z : Vec I K := Sum.elim (fun _ => t 0) (fun _ => t 1)
  have a : pairAt i z = t := by funext j; fin_cases j <;> rfl
  have eq := h g z i
  rw [e,h,ite_eq_left rfl,ite_eq_left rfl,a] at eq
  exact eq.symm

include h in
theorem in_range (g : GroupSp I K) (m : SpecialLinearGroup (Fin 2) K)
    (acts : ∀ v j, pairAt j (act g v) = if j = i then m.val *ᵥ pairAt j v else pairAt j v) :
    g ∈ f.range := by
  refine ⟨m,Subtype.ext (Matrix.ext_of_mulVec_single fun l => ?_)⟩
  have eq (j) := (h m (basis K l) j).trans (acts _ j).symm
  funext k
  cases k with
  | inl j => exact congrFun (eq j) 0
  | inr j => exact congrFun (eq j) 1

include h in
theorem x_mem (t : K) : x i t ∈ f.range := by
  apply h.in_range _ ⟨!![1,t;0,1],by simp [det_fin_two]⟩
  intro v j
  obtain ⟨a,b,rfl⟩ := split v
  erw [x,upperShear,upper_act]
  simp only [RankOne.param,ReflectionRoot.first,smul_mulVec,pairAt,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,mulVec_diagonal]
  by_cases e : j = i
  · subst j
    funext l
    fin_cases l <;> simp [mulVec,dotProduct,Fin.sum_univ_two]
  simp [e]

include h in
theorem y_mem (t : K) : y i t ∈ f.range := by
  apply h.in_range _ ⟨!![1,0;t,1],by simp [det_fin_two]⟩
  intro v j
  obtain ⟨a,b,rfl⟩ := split v
  erw [y,lowerShear,lower_act]
  simp only [RankOne.param,ReflectionRoot.first,smul_mulVec,pairAt,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,mulVec_diagonal]
  by_cases e : j = i
  · subst j
    funext l
    fin_cases l <;> simp [mulVec,dotProduct,Fin.sum_univ_two]
  simp [e]

end
end ACSP.Sp.ActsOnPair
