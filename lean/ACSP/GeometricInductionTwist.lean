import ACSP.ToralReciprocityChoice

/-! # The cyclotomic twist for the diagonal Levi in GL₃

Fargues–Scholze IX.7 use unnormalized induction and degree +1 for
geometric Frobenius. In the arithmetic Weil group of this project the
geometric degree is minus the recorded degree. Use geometric reciprocity
for the inducing character as well. -/
namespace ACSP.Picard.Sim
open Matrix LocalInertia ClassSet Weil
open scoped Matrix
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "G" => GroupAt ℚ_[t] I
local notation "W" => weil t

/-- Multiply the three positive coroots at a square root of q.
The answer does not depend on that square root. -/
theorem three_coroots (q u : kˣ) (sq : u^2 = q) (i : I) :
    (![u,u⁻¹,1] : Fin 3 → kˣ) * ![u,1,u⁻¹] * ![1,u,u⁻¹] = inverseHalf q i := by
  subst q
  funext j
  fin_cases j <;> simp [inverseHalf,pow_two]

def geometricTwist (t : ℕ) [Fact t.Prime] (I : Type) (q : kˣ) :
    weil t →* Torus k I where
  toFun w := (1,fun i j => inverseHalf q i j ^ (-w.val.2.toAdd))
  map_one' := Prod.ext rfl (funext fun i => funext fun j => zpow_zero _)
  map_mul' x y := by
    refine Prod.ext (one_mul _).symm (funext fun i => funext fun j => ?_)
    change inverseHalf q i j ^ (-(x.val.2.toAdd + y.val.2.toAdd)) = _
    rw [neg_add,zpow_add]
    rfl

theorem geometricTwist_inertia (q : kˣ) {w : W} (deg : w.val.2 = 1) :
    geometricTwist t I q w = 1 := by
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  change inverseHalf q i j ^ (-w.val.2.toAdd) = 1
  simp [deg]

theorem geometric_parameter (χ : (T) →* kˣ) (w : W) :
    torusParameter χ⁻¹ w =
      (χ (multiplierUnit (artin t w)⁻¹),fun i j => χ (diagonalUnit i j (artin t w)⁻¹)) := by
  simp only [map_inv]
  rfl

variable [Fintype I]
theorem twist_unnormalized (q : kˣ) (χ : (T) →* kˣ) :
    geometricTwist t I q * torusParameter χ⁻¹ =
      torusParameter (normalized 1 (inverseHalf q) χ)⁻¹ := by
  apply MonoidHom.ext
  intro w
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · change 1 * (torusParameter χ w).1⁻¹ =
      (torusParameter (normalized 1 (inverseHalf q) χ) w).1⁻¹
    rw [one_mul,normalized_multiplier]
    simp [unramifiedTwist,torusParameter]
  change inverseHalf q i j ^ (-w.val.2.toAdd) * (χ (diagonalUnit i j (artin t w)))⁻¹ =
    (normalized 1 (inverseHalf q) χ (diagonalUnit i j (artin t w)))⁻¹
  rw [normalized,MonoidHom.mul_apply,torusTwist_coordinate,artin_degree,zpow_neg,mul_inv]

theorem twist_half_modulus (q : kˣ) (η : (T) →* kˣ) :
    geometricTwist t I q * torusParameter (halfModulus t I q * η)⁻¹ = torusParameter η⁻¹ := by
  have e : normalized 1 (inverseHalf q) (halfModulus t I q * η) = η :=
    mul_left_cancel (normalize_cancel q (halfModulus t I q * η))
  rw [twist_unnormalized,e]

end
end ACSP.Picard.Sim
