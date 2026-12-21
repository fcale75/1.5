import ACSP.IntegralTwist

/-!
# The parameter of a conjugate Frobenius twist of a single ball
-/
namespace ACSP.Sp.ThreeVariables
open Line Axis
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {ψ : P → kˣ} {c c' : P}
    (M : ThreeVariables ψ c) (N : ThreeVariables ψ c')
    (D : CharacterData ψ) [IsLocalRing D.O] (nc : c ≠ 0) (nc' : c' ≠ 0)
    {a : SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
    (cl : IsClopen (D.O : Set P)) (triv : ∀ r ∈ D.O, ψ r = 1) (half : (2:P)⁻¹ ∈ D.O)

include triv half in
theorem translated (hc : c ∈ D.O) (hci : c⁻¹ ∈ D.O) (hd : c' ∈ D.O) (hdi : c'⁻¹ ∈ D.O)
    (s : Pˣ) (hs : s.val ∈ D.O) (hi : s.inv ∈ D.O) (Q : ℕ) (eq : c' = c*((Q:P)*s.val))
    (α : k ≃+* k) (coeff : ∀ x, α x = x^Q) (g : SL P) (x : P) :
    let _ := D.compact
    let y := ball k D.O cl
    α ((M.unary D nc ha (Line.twist s g) y).val x) = (N.unary D nc' ha g y).val x := by
  let _ := D.compact
  let y := ball k D.O cl
  obtain ⟨h,mem,hg⟩ := upper_by_integral D.valuation g
  obtain ⟨r,t,he⟩ := upper_triangular hg
  have e : g = Line.n r * diag t * h⁻¹ := by rw [← he,mul_inv_cancel_right]
  have fix := M.integral_fixed D nc ha cl triv half hc hci
    (integral_twist s hs hi ((Line.integralMatrices D.O).inv_mem mem))
  have fix' := N.integral_fixed D nc' ha cl triv half hd hdi
    ((Line.integralMatrices D.O).inv_mem mem)
  have value (z : P) : α (y.val z) = y.val z := by
    by_cases hz : z ∈ D.O
    · rw [show y.val z = 1 from ball_on D.O cl hz,map_one]
    · rw [show y.val z = 0 from ball_off D.O cl hz,map_zero]
  change α ((M.unary D nc ha (Line.twist s g) y).val x) = (N.unary D nc' ha g y).val x
  rw [e,map_mul (Line.twist s),map_mul (Line.twist s),twist_n,twist_diag,
    map_mul (M.unary D nc ha),LinearEquiv.mul_apply,fix,
    map_mul (N.unary D nc' ha),LinearEquiv.mul_apply,fix',
    map_mul (M.unary D nc ha),LinearEquiv.mul_apply,unary_upper,unary_diag,
    map_mul (N.unary D nc' ha),LinearEquiv.mul_apply,unary_upper,unary_diag,
    map_mul α,value,coeff,← Units.val_pow_eq_pow_val,← Balls.phase_nat D,
    show (Q:P)*(s.val*r*(c*x^2)) = r*(c'*x^2) by rw [eq]; ring]

end
end ACSP.Sp.ThreeVariables

namespace ACSP.Balls
noncomputable section
variable {T k G X V : Type} [Group T] [Group G] [Field k] [AddCommGroup V] [Module k V]
    {i : G →* T} {ω : G →* V ≃ₗ[k] V} {y : V} {b : T → k}

theorem Coeff.relations (ev : V →ₗ[k] X → k)
    (h : Coeff i (fun g => ev (ω g y)) b) : b ∈ relations i ω y := by
  obtain ⟨L,eq⟩ := h
  intro s a zero t
  have z := congrArg (fun f => L (ev f) t) zero
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,
    Pi.zero_apply,eq] using z

end
end ACSP.Balls
