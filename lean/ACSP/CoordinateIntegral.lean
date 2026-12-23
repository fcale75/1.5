import ACSP.CoordinateBall

/-!
# Changing the parameter by a unit

The integral upper shears fix the integral ball. Since w(1)
preserves its line, the same holds for lower shears. Thus w(u)
fixes the ball for every unit u. The relation between w(su) and
w(s) now gives equality on the ball.
-/
namespace ACSP.Sp.Gauss.Coordinate
open Matrix Parameter Weil
open scoped Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (j : I)
variable {P k : Type} [NontriviallyNormedField P] [Field k]
    {O : Subring P} {ψ : P → kˣ} {A : Base O ψ}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

theorem integral_iff (O : Subring P) (s : Pˣ) (x : I → P) :
    integral j O s x ↔ s.val * x j ∈ O ∧ ∀ i, i ≠ j → x i ∈ O := by
  simp only [integral,D,mulVec_diagonal]
  constructor
  · intro h
    exact ⟨by simpa using h j,fun i hi => by simpa [hi] using h i⟩
  rintro ⟨h,g⟩ i
  by_cases e : i = j
  · simpa [e] using h
  simpa [e] using g i e

def tailSum (x : I → P) := ∑ i ∈ Finset.univ.erase j, x i ^ 2

theorem tail_mem {O : Subring P} (x : I → P) (hx : ∀ i, i ≠ j → x i ∈ O) :
    tailSum j x ∈ O := O.sum_mem (fun i hi => O.pow_mem (hx i (Finset.mem_erase.mp hi).1) _)

theorem quad (s : Pˣ) (x : I → P) :
    x ⬝ᵥ D j s *ᵥ x = s.val * x j ^ 2 + tailSum j x := by
  rw [dotProduct,← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [D,mulVec_diagonal]
    ring
  apply Finset.sum_congr rfl
  intro i hi
  simp [D,mulVec_diagonal,(Finset.mem_erase.mp hi).1,pow_two]

variable (H : Model A ω) (ball : Ball O φ)
include H ball

theorem integral_shear (B : Matrix I I P) (h : B.IsSymm)
    (mem : ∀ x : (I → P), (∀ i, x i ∈ O) → x ⬝ᵥ B *ᵥ x ∈ O) : ω (upper B h) φ = φ := by
  apply Subtype.ext
  funext x
  rw [H.shear]
  by_cases hx : ∀ i, x i ∈ O
  · rw [div_eq_mul_inv,A.trivial _ (O.mul_mem (mem x hx) A.half),Units.val_one,one_mul]
  rw [ball.2 x hx,mul_zero]

theorem fix_down (s : Pˣ) (hs : s.val ∈ O) : ω (down j s) φ = φ := by
  apply integral_shear H ball
  intro x hx
  rw [neg_mulVec,dotProduct_neg,quad j]
  exact O.neg_mem (O.add_mem (O.mul_mem hs (O.pow_mem (hx j) _)) (tail_mem j x fun i _ => hx i))

theorem fix_lower (s : Pˣ) (hs : s.val ∈ O) : ω (lower (D j s) (sym j s)) φ = φ := by
  have e := congrArg (fun g => ω g φ) (flip j s)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,fix_down j H ball s hs,
    scalar_one j H ball,map_smul] at e
  exact (smul_right_injective _ (coeff_ne j H ball 1)) e.symm

theorem unit_exchange (u : Pˣ) (hu : u.val ∈ O) (inv : (u⁻¹).val ∈ O) : ω (w j u) φ = φ := by
  rw [w,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,fix_down j H ball u hu,
    fix_lower j H ball u⁻¹ inv,fix_down j H ball u hu]

theorem same_exchange (s u : Pˣ) (hu : u.val ∈ O) (inv : (u⁻¹).val ∈ O) :
    ω (w j (s*u)) φ = ω (w j s) φ := by
  have e := congrArg (fun g => ω g φ) (relation j s u)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,unit_exchange j H ball u hu inv,
    unit_exchange j H ball 1 O.one_mem (by simp)] at e
  exact e

omit ball in
theorem down_zero (s : Pˣ) (f : Test k I P) : (ω (down j s) f).val 0 = f.val 0 := by
  rw [down,H.shear,zero_dotProduct,zero_div,A.trivial _ O.zero_mem,Units.val_one,one_mul]

end
end ACSP.Sp.Gauss.Coordinate

