import ACSP.ThetaRational

/-!
# The two opposite translates in the local construction
-/
namespace ACSP.Sp.Parameter
open Matrix Weil ReflectionRoot
noncomputable section
variable {k I P Z : Type} [Field k] [Fintype I] [DecidableEq I] [Field P]
    [TopologicalSpace P] [IsTopologicalRing P]
    {ψ : Multiplicative P →* kˣ} {O : Subring P} {φ : Test k I P}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}
    [AddCommGroup Z] [Module k Z] {u : Vec I P → Z ≃ₗ[k] Z}
    {T : Test k I P →ₗ[k] Z}

variable (M : Weil.Model P (I → P) ω)
    (eval : ∀ f, M.val f = f.val) (ball : Ball O φ)

include eval ball in
omit [IsTopologicalRing P] in
theorem Ball.even : ω M.J φ = φ := by
  apply M.inj
  funext x
  rw [M.reflect,eval,ball.reflect]

include eval ball in
theorem Ball.pair (int : Theta.Intertwines (op lc) u T) (i : I) (a : P) :
    T (M.difference (op lc (ReflectionRoot.shift i a) φ)) =
      u (ReflectionRoot.shift i a) (T φ) + u (-(ReflectionRoot.shift i a)) (T φ) := by
  have e : ω M.J (op lc (ReflectionRoot.shift i a) φ) = op lc (-(ReflectionRoot.shift i a)) φ := by
    have neg : -ReflectionRoot.shift i a = Sum.elim (0 : I → P) (-(Pi.single i a : I → P)) := by
      ext (j|j)
      · exact neg_zero
      · rfl
    apply M.inj
    funext x
    rw [M.reflect,eval,eval,neg]
    let y : I → P := Pi.single i a
    have eq : -x - y = -(x - -y) := by abel
    unfold op ReflectionRoot.shift
    simp only [apply_pair,zero_dotProduct,zero_add,ofAdd_zero,map_one,Units.val_one,one_mul]
    rw [eq,ball.reflect]
  rw [Weil.Model.difference,LinearMap.add_apply,LinearEquiv.coe_coe,LinearMap.id_apply,
    e,map_add,int,int,add_comm]

end
end ACSP.Sp.Parameter
