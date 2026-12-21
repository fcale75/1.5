import ACSP.OctonionGram

/-! # Nonzero values of the two quadratic forms used to choose a plane -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section
variable {K O : Type} [Field K] [CharZero K] [NonAssocRing O] [Module K O]
    [StarRing O] [Nontrivial O] [IsScalarTower K O O] [SMulCommClass K O O]
    (M : Composition K O)
local notation "q" => M.polarPure

variable [FiniteDimensional K O] (dim : finrank K O = 8) (nd : M.Nondegenerate)

include dim in
theorem pure_perp (x : O) : ∃ t : O, M.pure t ≠ 0 ∧ q x t = 0 := by
  let L := M.realPart.prod (q x)
  have ne : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [finrank_prod,dim]
  obtain ⟨t,h,n⟩ := (Submodule.ne_bot_iff _).mp ne
  have eq : (M.re t,q x t) = (0,0) := LinearMap.mem_ker.mp h
  simp only [Prod.mk.injEq] at eq
  exact ⟨t,by simpa [pure,eq.1] using n,eq.2⟩

include dim nd in
theorem nonzero_gram {x : O} (nx : M.pure x ≠ 0) : ∃ y : O, M.pureGram x y ≠ 0 := by
  by_contra! zero
  by_cases n : q x x = 0
  · exact nx (M.polar_radical nd x fun y => by
      simpa [pureGram,n] using zero y)
  obtain ⟨t,nt,perp⟩ := M.pure_perp dim x
  have tt : q t t = 0 := by simpa [pureGram,perp,n] using zero t
  apply nt
  apply M.polar_radical nd
  intro y
  have eq : q x x * (q t y + q t y) = 0 := by
    have h := zero (t+y)
    simp only [pureGram,map_add,LinearMap.add_apply,perp,tt,M.polar_sym y t] at h
    have u := zero y
    unfold pureGram at u
    linear_combination h - u
  have h := (mul_eq_zero.mp eq).resolve_left n
  rw [← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

include dim nd in
theorem nonzero_pure_norm : ∃ t : O, q t t ≠ 0 := by
  obtain ⟨x,n,_⟩ := M.pure_perp dim 0
  by_contra! zero
  apply n
  apply M.polar_radical nd
  intro y
  have h := zero (x+y)
  rw [map_add M.polarPure,LinearMap.add_apply,map_add,map_add,M.polar_sym y x,zero x,zero y,
    zero_add,add_zero,← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

end
end ACSP.Cayley.Composition
