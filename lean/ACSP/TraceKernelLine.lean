import ACSP.TwoTraceTriangular
import ACSP.WildTraces

/-! # A nontrivial element invisible to the trace fixes an invariant line -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k] [CharZero k] (ρ : G →* GL (Fin 2) k)

/-- A translation preserving the trace function on the whole group. -/
def Invisible (g : G) : Prop := ∀ h, (ρ (g*h)).val.trace = (ρ h).val.trace

omit [CharZero k] in
theorem Invisible.change {ρ : G →* GL (Fin 2) k} {g : G} (h : Invisible ρ g)
    (B : GL (Fin 2) k) : Invisible (basisChange ρ B) g := by
  intro x
  rw [trace_change,trace_change,h x]

theorem unipotent_of_invisible {g : G} (h : Invisible ρ g) :
    (ρ g).val.trace = 2 ∧ (ρ g).val.det = 1 := by
  have tr : (ρ g).val.trace = 2 := by
    simpa [trace_fin_two,one_add_one_eq_two] using h 1
  have sq : ((ρ g).val ^ 2).trace = 2 := by
    rw [pow_two,← Units.val_mul,← map_mul,h g,tr]
  have dt := Hecke.Wild.twice_det (ρ g).val
  rw [tr,sq] at dt
  refine ⟨tr,mul_left_cancel₀ (two_ne_zero (α := k)) ?_⟩
  rw [dt]
  ring

theorem upper_invisible {g : G} (h : Invisible ρ g) (up : (ρ g).val 1 0 = 0) :
    (ρ g).val 0 0 = 1 ∧ (ρ g).val 1 1 = 1 := by
  obtain ⟨tr,dt⟩ := unipotent_of_invisible ρ h
  rw [trace_fin_two] at tr
  rw [det_fin_two,up,mul_zero,sub_zero] at dt
  have a : (ρ g).val 0 0 = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination (ρ g).val 0 0 * tr - dt
  exact ⟨a,by simpa only [a,one_mul] using dt⟩

theorem common_line_of_invisible [IsAlgClosed k] {g : G}
    (h : Invisible ρ g) (nz : ρ g ≠ 1) :
    ∃ B : GL (Fin 2) k, ∀ x, (basisChange ρ B x).val 1 0 = 0 := by
  obtain ⟨B,up⟩ := upper_one_element ρ g
  let σ := basisChange ρ B
  obtain ⟨a,b⟩ := upper_invisible σ (h.change B) up
  change (σ g).val 1 0 = 0 at up
  have ne : (σ g).val 0 1 ≠ 0 := by
    intro z
    have eq : σ g = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [up,a,b,z]
    exact nz ((map_eq_one_iff _ (MulAut.conj B).injective).mp eq)
  refine ⟨B,fun x => ?_⟩
  have e : (σ (g*x)).val.trace = (σ x).val.trace := h.change B x
  simp only [map_mul,Units.val_mul,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    up,a,b,one_mul,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp (add_eq_left.mp (add_right_cancel e))).resolve_left ne

end
end ACSP.TwoLines
