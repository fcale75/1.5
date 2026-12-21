import ACSP.TraceKernelLine

/-! # A continuous representation with maximal kernel for a given trace in dimension two -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k] (ρ : G →* GL (Fin 2) k)

def diagonalPart (up : ∀ x, (ρ x).val 1 0 = 0) : G →* GL (Fin 2) k :=
  let d : G →* Two k := {
    toFun g := diagonal (fun i => (ρ g).val i i)
    map_one' := by simp
    map_mul' g h := by
      rw [diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,up] }
  d.toHomUnits

variable [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))

include ct in
theorem continuous_change (B : GL (Fin 2) k) (i j : Fin 2) :
    Continuous (fun g => (basisChange ρ B g).val i j) := by
  change Continuous (fun g => (B * ρ g * B⁻¹).val i j)
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two]
  fun_prop

omit [IsTopologicalRing k] in
include ct in
theorem continuous_diagonalPart (up : ∀ x, (ρ x).val 1 0 = 0) (i j : Fin 2) :
    Continuous (fun g => (diagonalPart ρ up g).val i j) := by
  change Continuous (fun g => (diagonal (fun a => (ρ g).val a a)) i j)
  by_cases e : i = j
  · subst j
    simpa using ct i i
  simpa [diagonal_apply_ne _ e] using (continuous_const (X := G) (y := (0 : k)))

omit [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k] in
theorem diagonal_trace (up : ∀ x, (ρ x).val 1 0 = 0) (g : G) :
    (diagonalPart ρ up g).val.trace = (ρ g).val.trace := by
  change (diagonal (fun i => (ρ g).val i i)).trace = _
  simp [trace_fin_two]

include ct in
theorem maximal_trace_kernel [CharZero k] [IsAlgClosed k] :
    ∃ π : G →* GL (Fin 2) k, (∀ i j, Continuous (fun g => (π g).val i j)) ∧
      (∀ g, (π g).val.trace = (ρ g).val.trace) ∧
      ∀ g, Invisible ρ g → π g = 1 := by
  by_cases all : ∀ g, Invisible ρ g → ρ g = 1
  · exact ⟨ρ,ct,fun _ => rfl,all⟩
  push Not at all
  obtain ⟨g,h,nz⟩ := all
  obtain ⟨B,up⟩ := common_line_of_invisible ρ h nz
  let σ := basisChange ρ B
  refine ⟨diagonalPart σ up,continuous_diagonalPart σ (continuous_change ρ ct B) up,
    fun x => (diagonal_trace σ up x).trans (trace_change B x),?_⟩
  intro x hx
  obtain ⟨a,b⟩ := upper_invisible σ (hx.change B) (up x)
  apply Units.ext
  change diagonal (fun i => (σ x).val i i) = (1 : Two k)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,b]

end
end ACSP.TwoLines
