import ACSP.DepthSmoothTower

/-! # Scaling the Weil parameter and identifying the two images of reflection -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}

omit [Fintype I] [DecidableEq I] in
theorem scale_mul (a b : Pˣ) (x : Vec I P) : scale (a*b) x = scale a (scale b x) := by
  obtain ⟨u,y,rfl⟩ := Sp.split x
  rw [pair,pair,pair,smul_smul,Units.val_mul]

theorem change_mul (a b : Pˣ) (g : GroupSp I P) :
    change (a*b) g = change a (change b g) := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  change act (transfer (a*b) g) _ = act (transfer a (transfer b g)) _
  rw [transfer_act,transfer_act,transfer_act,_root_.mul_inv_rev,scale_mul,scale_mul]

variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c

theorem scale_action (c s : Pˣ) (g : GroupSp I P) :
    A.action i c (change s g) = A.action i (c*s) g := by
  have h : Base.twice (c*s) = Base.twice c * s := Units.ext (mul_assoc _ _ _).symm
  simp only [Base.action,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,h,change_mul]

theorem difference_eq (c s : Pˣ) :
    (fullModel A i c).difference = (fullModel A i s).difference := by
  have refl (a : Pˣ) (f : Test k I P) (x : I → P) :
      ((fullModel A i a).difference f).val x = f.val (-x) + f.val x := by
    exact congrArg (· + f.val x) ((fullModel A i a).reflect f x)
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  rw [refl,refl]

end
end ACSP.Sp.Parameter.Depth
