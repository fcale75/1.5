import ACSP.HurwitzEvaluationKernel

/-! # The two other ranks on the simple submodule

In the untwisted case the additional cocycle is the coboundary
of any lift of 1 in Y. In particular the cocycle obtained from
the point mass at zero generates first cohomology.
-/
namespace ACSP.Hurwitz.Subspace
open Words Presentation Large BaseField Module groupCohomology
noncomputable section

variable {k : Type} [Field k] {S Y : Rep.{0} k H}
    (j : S →ₗ[k] Y) (eq : ∀ g x, j (S.ρ g x) = Y.ρ g (j x))
    (inj : Function.Injective j) (e : Y →ₗ[k] k) (ker : e.ker = j.range)

variable {n : ℕ} (s : Basis (Fin n) k S) (y : Basis (Fin (n+1)) k Y)
    (free : ∀ x : Y, Y.ρ A x = x → Y.ρ B x = x → x = 0)
    (rank : (matrix Y y).rank = n+1)

include inj eq ker free rank in
theorem plain (triv : ∀ g : Gen, ∀ x : Y, e (Y.ρ (PresentedGroup.of g) x) = e x) :
    (matrix S s).rank = n-1 ∧ finrank k (H1 S) = 1 ∧
    Function.Bijective (project j eq) := by
  let : FiniteDimensional k S := Module.Finite.of_basis s
  let : FiniteDimensional k Y := Module.Finite.of_basis y
  have h := trivial_quotient j eq inj e ker (cob_onto y free rank) triv
  have i := project_injective j eq inj
  have same := LinearMap.finrank_range_of_inj i
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at same
  have ds := solution_dimension S
  have dy := solution_dimension Y
  rw [← matrix_stack S s,finrank_eq_card_basis s,Fintype.card_fin] at ds
  rw [← matrix_stack Y y,rank,finrank_eq_card_basis y,Fintype.card_fin] at dy
  have co := rank_formula S s (sub_free j eq inj free)
  rw [Fintype.card_fin] at co
  exact ⟨by omega,by omega,i,h⟩

include inj eq ker free rank in
theorem square (t : k) (nt : t ≠ 1) (tw : ∀ x : Y, e (Y.ρ A x) = t * e x) :
    (matrix S s).rank = n ∧ finrank k (H1 S) = 0 ∧ Function.Surjective (cob S) := by
  let : FiniteDimensional k S := Module.Finite.of_basis s
  have onto := nontrivial_quotient j eq inj e ker (cob_onto y free rank) (by
    intro x h
    rw [tw] at h
    exact (mul_eq_zero.mp (show (t-1) * e x = 0 by rw [sub_mul,h,one_mul,sub_self])).resolve_left
      (sub_ne_zero.mpr nt))
  have f := sub_free j eq inj free
  have dim := LinearMap.finrank_range_of_inj (cob_injective S f)
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
  have d := solution_dimension S
  rw [← matrix_stack S s,dim,finrank_eq_card_basis s,Fintype.card_fin] at d
  have co := rank_formula S s f
  rw [Fintype.card_fin] at co
  exact ⟨by omega,by omega,onto⟩

include eq ker free in
theorem evaluation_nonzero {v : Y} (unit : e v = 1) (z : (stack S).ker)
    (hz : project j eq z = cob Y v) : z ∉ (cob S).range := by
  rintro ⟨x,rfl⟩
  rw [project_cob] at hz
  have he := cob_injective Y free hz
  have w : v ∈ e.ker := by rw [ker]; exact ⟨x,he⟩
  exact one_ne_zero (unit.symm.trans (LinearMap.mem_ker.mp w))

include inj eq ker free rank in
theorem generate (triv : ∀ g : Gen, ∀ x : Y, e (Y.ρ (PresentedGroup.of g) x) = e x)
    {v : Y} (unit : e v = 1) :
    ∃ z : (stack S).ker, project j eq z = cob Y v ∧ z ∉ (cob S).range ∧
      ∀ z' : (stack S).ker, ∃ a : k, ∃ x : S, z' = a • z + cob S x := by
  have all := cob_onto y free rank
  obtain ⟨z,hz⟩ := trivial_quotient j eq inj e ker all triv (cob Y v)
  refine ⟨z,hz,evaluation_nonzero j eq e ker free unit z hz,?_⟩
  intro w
  obtain ⟨u,hu⟩ := all (project j eq w)
  have h : u - e u • v ∈ j.range := by
    rw [← ker,LinearMap.mem_ker,map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self]
  obtain ⟨x,hx⟩ := h
  refine ⟨e u,x,project_injective j eq inj ?_⟩
  rw [map_add,map_smul,hz,project_cob,hx,map_sub,map_smul,hu,add_sub_cancel]

end
end ACSP.Hurwitz.Subspace
