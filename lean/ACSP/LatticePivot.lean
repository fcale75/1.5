import ACSP.LatticeTest
import ACSP.UnipotentTest

/-!
# A rank-one matrix preserving two lattices

Let d = Lᵢⱼ be a largest entry of L. Take M = L Eⱼₖ / d, where k is
the row other than i. Both M and L⁻¹ M L are integral. Moreover the
pairing with the character matrix is exactly a or −b, independently of L.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P} {ψ : P → kˣ} {a b q s : P}

theorem both_orders (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (a b : P) (L : GL (Fin 2) P) :
    ∃ M ∈ integralRing O, L.inv * M * L.val ∈ integralRing O ∧ M.det = 0 ∧
      (trace (dual a b * M) = a ∨ trace (dual a b * M) = -b) := by
  have nz : ∃ i j, L.val i j ≠ 0 := by
    by_contra! h
    exact L.ne_zero (Matrix.ext h)
  obtain ⟨i,j,h⟩ := nz
  obtain ⟨⟨r,c⟩,ne,bound⟩ := Picard.largest val (fun x : Fin 2 × Fin 2 => L.val x.1 x.2)
    (i,j) h
  let d := L.val r c
  change d ≠ 0 at ne
  let l : Fin 2 := 1 - r
  let Y := single c l d⁻¹
  refine ⟨L.val * Y,mem_integralRing.mpr ?_,?_,?_,?_⟩
  · intro u v
    by_cases e : v = l
    · subst v
      rw [show Y = single c l d⁻¹ from rfl,mul_single_apply_same,mul_comm]
      exact bound (u,c)
    rw [show Y = single c l d⁻¹ from rfl,mul_single_apply_of_ne _ _ _ _ _ e]
    exact O.zero_mem
  · rw [← Matrix.mul_assoc,L.inv_val,Matrix.one_mul]
    apply mem_integralRing.mpr
    intro u v
    by_cases e : u = c
    · subst u
      rw [show Y = single c l d⁻¹ from rfl,single_mul_apply_same]
      exact bound (l,v)
    rw [show Y = single c l d⁻¹ from rfl,single_mul_apply_of_ne _ _ _ _ _ e]
    exact O.zero_mem
  · rw [det_mul]
    have e : Y.det = 0 := by
      simp only [Y,det_fin_two,single_apply]
      fin_cases c <;> simp
    rw [e,mul_zero]
  · rw [← Matrix.mul_assoc,trace_mul_comm,show Y = single c l d⁻¹ from rfl,
      trace_single_mul,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two]
    have eq : d⁻¹ * L.val r c = 1 := inv_mul_cancel₀ ne
    fin_cases r
    · left
      simp [l,dual,d] at eq ⊢
      linear_combination a * eq
    · right
      simp [l,dual,d] at eq ⊢
      linear_combination b * eq

/-- The determinant-one correction to a rank-one perturbation.
For d = (1 + q x tr M)⁻¹, the element 1 + q X equals
d (1 + q x M)². -/
def corrected (x d : P) (M : Binary P) : Binary P :=
  (x * (1 + d)) • M - (x * d * trace M) • (1 : Binary P)

theorem corrected_det {x d : P} {M : Binary P} (rank : M.det = 0)
    (unit : d * (1 + q*x*trace M) = 1) : (1 + q • corrected x d M).det = 1 := by
  have eq : 1 + q • corrected x d M = d • (1 : Binary P) + (q*x*(1+d)) • M := by
    have h : (1 : P) - q * (x * d * trace M) = d := by linear_combination -unit
    rw [corrected,smul_sub,← mul_smul,← mul_smul,← mul_assoc,← add_sub_assoc,
      add_sub_right_comm]
    have e := congrArg (fun z : P => z • (1 : Binary P)) h
    simp only [sub_smul,one_smul] at e
    rw [e]
  have det (y : P) : (d • (1 : Binary P) + y • M).det =
      d * (d + y * trace M) + y^2 * M.det := by
    simp [det_fin_two,trace,Fin.sum_univ_two]
    ring
  have h : d + q*x*(1+d) * trace M = 1 + q*x*trace M := by linear_combination unit
  rw [eq,det,rank,mul_zero,add_zero,h,unit]

theorem corrected_trace (x d a b : P) (M : Binary P) :
    trace (dual a b * corrected x d M) = x * (1+d) * trace (dual a b * M) := by
  have zero : trace (dual a b) = 0 := by simp [dual,trace,Fin.sum_univ_two]
  rw [corrected,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_sub,
    trace_smul,trace_smul,zero,smul_zero,sub_zero,smul_eq_mul]

theorem integral_trace {M : Binary P} (hM : M ∈ integralRing O) : trace M ∈ O :=
  O.sum_mem (fun i _ => mem_integralRing.mp hM i i)

theorem corrected_integral {x d : P} {M : Binary P}
    (hx : x ∈ O) (hd : d ∈ O) (hM : M ∈ integralRing O) :
    corrected x d M ∈ integralRing O :=
  (integralRing O).sub_mem (integral_smul (O.mul_mem hx (O.add_mem O.one_mem hd)) hM)
    (integral_smul (O.mul_mem (O.mul_mem hx hd) (integral_trace hM)) (integralRing O).one_mem)

theorem corrected_conjugate {x d : P} {M : Binary P} {L : GL (Fin 2) P}
    (hx : x ∈ O) (hd : d ∈ O) (hM : M ∈ integralRing O)
    (int : L.inv * M * L.val ∈ integralRing O) :
    L.inv * corrected x d M * L.val ∈ integralRing O := by
  rw [corrected,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,L.inv_val]
  exact (integralRing O).sub_mem (integral_smul (O.mul_mem hx (O.add_mem O.one_mem hd)) int)
    (integral_smul (O.mul_mem (O.mul_mem hx hd) (integral_trace hM)) (integralRing O).one_mem)

end
end ACSP.Sp.Line
