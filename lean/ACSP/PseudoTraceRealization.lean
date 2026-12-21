import ACSP.PseudoTraceMinor

/-! # Continuous realization of a two-dimensional pseudocharacter -/
namespace ACSP.TwoLines.PseudoTrace
open Matrix
open scoped Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k] [CharZero k] {t : G → k} (h : PseudoTrace t)
    {s : G} (r : Roots t s)

include h r in
theorem Roots.factorization :
    ∃ (p q : G) (c : k), ∀ x y, r.defect x y = r.defect x q * (c * r.defect p y) := by
  by_cases all : ∀ x y, r.defect x y = 0
  · exact ⟨1,1,0,by simp [all]⟩
  push Not at all
  obtain ⟨p,q,nz⟩ := all
  refine ⟨p,q,(r.defect p q)⁻¹,fun x y => ?_⟩
  apply mul_right_cancel₀ nz
  rw [r.minor h x y p q]
  field_simp

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
    (ct : Continuous t)

include ct h r in
theorem Roots.realization :
    ∃ ρ : G →* GL (Fin 2) k, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ g, (ρ g).val.trace = t g := by
  obtain ⟨p,q,c,hc⟩ := r.factorization h
  let A (x : G) : Two k := !![r.a x,r.defect x q;c * r.defect p x,r.b x]
  have one : A 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Roots.defect,r.one_a h,r.one_b h]
  have mul (x y : G) : A (x*y) = A x * A y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.mul_apply,Fin.sum_univ_two]
    · rw [r.forward,hc x y]
    · rw [r.left_product h]; ring
    · rw [r.right_product h]; ring
    · rw [r.reverse h,hc y x]; ring
  let π : G →* Two k := ⟨⟨A,one⟩,mul⟩
  refine ⟨π.toHomUnits,?_,?_⟩
  · intro i j
    change Continuous (fun g => A g i j)
    have ca : Continuous r.a := by unfold Roots.a; simp only [div_eq_mul_inv]; fun_prop
    have cb : Continuous r.b := ct.sub ca
    have c₁ : Continuous (fun x => r.defect x q) := by unfold Roots.defect; fun_prop
    have c₂ : Continuous (fun x => r.defect p x) := by unfold Roots.defect; fun_prop
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  · intro x
    change (A x).trace = _
    simpa [A,trace_fin_two] using r.add x

include ct h in
theorem realization [IsAlgClosed k] :
    ∃ ρ : G →* GL (Fin 2) k, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      ∀ g, (ρ g).val.trace = t g := by
  by_cases all : ∀ x, t x^2 = 4 * determinant t x
  · let m : G →* k := {
      toFun x := t x / 2
      map_one' := by rw [h.two,div_self two_ne_zero]
      map_mul' := h.repeated all }
    let π : G →* Two k := (Matrix.scalar (Fin 2)).toMonoidHom.comp m
    refine ⟨π.toHomUnits,?_,?_⟩
    · intro i j
      change Continuous (fun g => Matrix.scalar (Fin 2) (t g / 2) i j)
      simp only [scalar_apply,diagonal_apply,div_eq_mul_inv]
      split <;> fun_prop
    · intro g
      change (Matrix.scalar (Fin 2) (t g / 2)).trace = t g
      simp only [trace_fin_two,scalar_apply,diagonal_apply_eq]
      ring
  push Not at all
  obtain ⟨x,hx⟩ := all
  obtain ⟨u⟩ := distinct x hx
  exact u.realization h ct

end
end ACSP.TwoLines.PseudoTrace
