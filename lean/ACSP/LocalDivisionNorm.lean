import ACSP.TracePlaneUnits

/-! # Odd valuation from the orthogonal complement and surjectivity of the norm -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

variable {D : Type} [DivisionRing D] [Algebra (v.adicCompletion F) D] [StarRing D]
    (B : QuaternionModel (v.adicCompletion F) D)
local notation "ι" => algebraMap (v.adicCompletion F) D

theorem plane_even {u : D} (one : ‖B.nrd u‖ = 1)
    (far : ∀ c : K, 1 ≤ ‖B.nrd (u - ι c)‖) {t : K} (nt : t ≠ 0) (h : SquareSize t) :
    ∃ x y : K, B.nrd (y • u - ι x) = t := by
  obtain ⟨r,e⟩ := h
  have nr : r ≠ 0 := by
    intro z
    exact nt (norm_eq_zero.mp (by simpa [z] using e))
  have size : ‖t/r^2‖ = 1 := by
    rw [norm_div,norm_pow,← e,div_self (norm_ne_zero_iff.mpr nt)]
  obtain ⟨x,y,eq⟩ := plane_units v B one far size
  refine ⟨r*x,r*y,?_⟩
  rw [mul_smul,map_mul,← Algebra.smul_def r (ι x),← smul_sub,
    Algebra.smul_def,B.nrd_mul,B.nrd_field,eq,mul_div_cancel₀ _ (pow_ne_zero 2 nr)]

theorem odd_norm {u : D} (one : ‖B.nrd u‖ = 1)
    (far : ∀ c : K, 1 ≤ ‖B.nrd (u - ι c)‖) : ∃ p : D, p ≠ 0 ∧ ¬ SquareSize (B.nrd p) := by
  have ne : u ≠ star u := by
    intro h
    obtain ⟨c,hc⟩ := B.fixed h.symm
    have z := far c
    rw [hc,sub_self,(B.nrd_eq_zero _).mpr rfl,norm_zero] at z
    exact zero_lt_one.not_ge z
  obtain ⟨p,q,h⟩ := Reversal.perpendicular B ne
  refine ⟨p,h.np,fun even => ?_⟩
  have ev : SquareSize (-B.nrd p) := by unfold SquareSize; rw [norm_neg]; exact even
  obtain ⟨x,y,e⟩ := plane_even v B one far (neg_ne_zero.mpr (mt (B.nrd_eq_zero p).mp h.np)) ev
  exact missing_value B h.np h.sp h.pu x y e

theorem division_norm (t : K) (nt : t ≠ 0) : ∃ x : D, B.nrd x = t := by
  obtain ⟨u,one,far⟩ := unit_away v B
  obtain ⟨p,np,odd⟩ := odd_norm v B one far
  have n := mt (B.nrd_eq_zero p).mp np
  rcases (parity v n nt).resolve_left odd with h|h
  · obtain ⟨x,y,e⟩ := plane_even v B one far nt h
    exact ⟨_,e⟩
  obtain ⟨x,y,e⟩ := plane_even v B one far (div_ne_zero nt n) h
  exact ⟨(y • u - ι x)*p,by rw [B.nrd_mul,e,div_mul_cancel₀ _ n]⟩

end
end ACSP.LocalQuaternion

