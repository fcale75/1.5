import ACSP.HurwitzKernelFixed
import ACSP.SymplecticBaseChange
import ACSP.Completion

namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]


theorem factor_p (X : Matrix I I ℤ_[p]) (h : PadicInt.toZMod.mapMatrix X = 0) :
    ∃ Y : Matrix I I ℤ_[p], X = (p : ℤ_[p]) • Y := by
  have div (i j : I) : (p : ℤ_[p]) ∣ X i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker]
    exact congrArg (fun a : Matrix I I (ZMod p) => a i j) h
  choose y hy using div
  exact ⟨Matrix.of y,Matrix.ext hy⟩

theorem factor_sum (X : Matrix I I ℤ_[p]) (h : PadicInt.toZMod.mapMatrix X = 1) :
    ∃ Y : Matrix I I ℤ_[p], (∑ i ∈ Finset.range p, X^i) = (p : ℤ_[p]) • Y := by
  apply factor_p
  rw [map_sum]
  simp only [_root_.map_pow,h,one_pow,Finset.sum_const,Finset.card_range]
  ext i j
  simp [Matrix.smul_apply,nsmul_eq_mul]

theorem factor_power (X : Matrix I I ℤ_[p]) (h : PadicInt.toZMod.mapMatrix X = 1)
    (n : ℕ) : ∃ Y : Matrix I I ℤ_[p], X^(p^n) - 1 = (p : ℤ_[p])^n • Y := by
  induction n with
  | zero => exact ⟨X - 1,by simp⟩
  | succ n ih =>
    obtain ⟨Y,e⟩ := ih
    obtain ⟨Z,b⟩ := factor_sum (X^(p^n)) (by rw [_root_.map_pow,h,one_pow])
    refine ⟨Z*Y,?_⟩
    rw [pow_succ p,pow_mul,← geom_sum_mul,b,e,Matrix.mul_smul,Matrix.smul_mul,
      smul_smul,pow_succ]

end
end ACSP.Hurwitz.Integral
