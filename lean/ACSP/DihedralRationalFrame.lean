import ACSP.DihedralTwoAxes

/-! # Two commuting conditions and the common integral basis over the rationals -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
open QuaternionModel Module Isotropic
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
    {σ : ℚ →+* ℝ} {u : V} {a : ℚ}
    (sur : B.NormTheorem) (sig : Signature H σ u a)
local notation "ι" => algebraMap ℚ D
variable [CharZero D]

omit [Algebra ℚ D] in
theorem UnitPair.product_cancel (P : H.UnitPair) : P.U * P.s₀ = P.s₁ := by
  have sq : P.s₀ * P.s₀ = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change P.s₀.val (P.s₀.val x) = x
    have formula : P.s₀.val x = x - (H.h x P.first * 2) • P.first := UnitPair.unit_formula P.left x
    rw [formula]
    rw [map_sub,map_smul,P.s₀_first,smul_neg,sub_neg_eq_add,formula,sub_add_cancel]
  rw [UnitPair.U,mul_assoc,sq,mul_one]

include sig sur in
theorem rational_frame [FiniteDimensional D V] (defi : B.definite)
    {m : ℕ} (dim : 2 + m = finrank D V) :
    ∃ (x y : V) (P : H.addedLine.UnitPair), Nonempty (P.Frame m) ∧
      H.h x x = ι (1/2) ∧ H.h y y = 1 ∧
      (∀ z : V, z ≠ 0 → H.h z x = 0 → H.h z y = 0 →
        ∀ c : ℚ, H.h z z = ι c → 0 < σ c) ∧
      (∀ g : H.group, g.val x = x → Commute (H.addIdentity g) P.s₀) ∧
      (∀ g : H.group, g.val y = y → Commute (H.addIdentity g) (P.U * P.s₀)) := by
  obtain ⟨x,y,xx,yy,w,disj⟩ := rational_axes B sur sig (by omega)
  obtain ⟨P,f,c,d⟩ := H.reflection_frame B _ _ defi sur sig w dim
  have fix (g : H.group) (v : V) (h : g.val v = v) (z : V)
      (hz : z ∈ Submodule.span D {v}) : g.val z = z := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_smul,h]
  refine ⟨x,y,P,f,xx,yy,disj,fun g h => c g (fix g x h),?_⟩
  intro g h
  rw [P.product_cancel]
  exact d g (fix g y h)

end
end ACSP.Hermitian.Form
