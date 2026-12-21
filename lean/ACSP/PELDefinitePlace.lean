import ACSP.PolarizedDomain
import ACSP.PELRealTrace

/-! # The unique compatible complex structure at a definite place -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
variable (c : Fin 3 → ℝ)

def herm (x y : V) : ℂ :=
  ∑ i, x i * ((c i : ℂ) * conj (y i))

theorem herm_smul (r : ℂ) (x y : V) :
    herm c (r • x) y = r * herm c x y := by
  simp only [herm,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem herm_conj (x y : V) : conj (herm c x y) = herm c y x := by
  rw [herm,herm,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring

theorem herm_pos (hc : ∀ i, 0 < c i) (x : V) (hx : x ≠ 0) :
    0 < (herm c x x).re := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hx
  rw [herm,Complex.re_sum]
  have e (j) : (x j * ((c j : ℂ) * conj (x j))).re = c j * Complex.normSq (x j) := by
    rw [mul_left_comm,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re]
  simp only [e]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le (Complex.normSq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hc i) (Complex.normSq_pos.mpr h)⟩

structure Compatible (L : V → V) : Prop where
  linear : IsLinearMap ℂ L
  square : ∀ x, L (L x) = -x
  preserves : ∀ x y, herm c (L x) (L y) = herm c x y
  positive : ∀ x, x ≠ 0 → 0 < (herm c (L x) x).im

def standardI (x : V) := ι • x

theorem standardI_compatible (hc : ∀ i, 0 < c i) : Compatible c standardI := by
  refine ⟨⟨fun x y => smul_add _ x y,fun r x => smul_comm _ r x⟩,?_,?_,?_⟩
  · intro x
    rw [standardI,standardI,smul_smul,Complex.I_mul_I,neg_one_smul]
  · intro x y
    rw [standardI,standardI,herm_smul,← herm_conj,herm_smul,map_mul,Complex.conj_I,
      herm_conj,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  intro x hx
  rw [standardI,herm_smul,Complex.I_mul_im]
  exact herm_pos c hc x hx

/-- A nonzero vector in the negative imaginary eigenspace would have negative norm. -/
theorem definite_unique (hc : ∀ i, 0 < c i) {L : V → V} (h : Compatible c L) :
    L = standardI := by
  funext x
  let y := L x - ι • x
  suffices y = 0 from sub_eq_zero.mp this
  by_contra ne
  have eig : L y = (-ι) • y := by
    let f : V →ₗ[ℂ] V := h.linear.mk' L
    change f (L x - ι • x) = (-ι) • (L x - ι • x)
    rw [map_sub,map_smul,show f (L x) = -x from h.square x,smul_sub,smul_smul,neg_mul,
      Complex.I_mul_I,neg_neg,one_smul,neg_smul]
    change -x - ι • L x = _
    abel
  have p := h.positive y ne
  rw [eig,herm_smul,neg_mul,Complex.neg_im,Complex.I_mul_im] at p
  exact (not_lt.mpr (neg_nonpos.mpr (herm_pos c hc y ne).le)) p

end
end ACSP.Picard.Sim.PEL
