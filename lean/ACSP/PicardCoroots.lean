import ACSP.DualTorusWeights

/-! # Every ordered pair of distinct diagonal entries gives a coroot

In characteristic two use a nonidentity unit of the algebraically
closed field instead of a sign to distinguish the two coordinates. -/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix Classical
noncomputable section
variable {I k : Type} [Field k] [Infinite k]

theorem ratio_is_root (i : I) (r j : Fin 3) (ne : r ≠ j) :
    DualRoot (ratio (k := k) i r j) := by
  let X : I → Matrix (Fin 3) (Fin 3) k :=
    fun a => Matrix.of fun s u => if a = i ∧ s = r ∧ u = j then 1 else 0
  refine ⟨?_,0,X,?_,?_⟩
  · obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
    let a : Torus k I := (1,fun _ s => if s = r then Units.mk0 z hz.1 else 1)
    intro h
    have e := DFunLike.congr_fun h a
    apply hz.2
    simpa [ratio,a,Ne.symm ne] using congrArg Units.val e
  · intro h
    have e : X i r j = 0 := congrArg (fun p : k × (I → Matrix (Fin 3) (Fin 3) k) =>
      p.2 i r j) h
    simp [X] at e
  intro a
  refine Prod.ext (smul_zero _).symm (funext fun b => Matrix.ext fun s u => ?_)
  change (diagGL (a.2 b) * X b * ((diagGL (a.2 b))⁻¹).val) s u =
    (ratio i r j a : k) * X b s u
  rw [← map_inv,diagGL_val,diagGL_val,mul_diagonal,diagonal_mul]
  by_cases h : b = i ∧ s = r ∧ u = j
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp [X,ratio,div_eq_mul_inv]
  simp [X,h]

end
end ACSP.Picard.Sim
