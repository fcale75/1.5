import ACSP.BallIwasawa
import ACSP.BallRelations
import ACSP.SecondUnary

/-!
# Fourth powers preserve the relations of a single ball

For any translate of the characteristic function of the integers,
its fourth power is obtained by replacing x by 2x. It suffices to
check this for a shear and a dilation, since the integral subgroup
in the scaled coordinates fixes the ball.
-/
namespace ACSP.Sp.ThreeVariables
open Line Axis Balls
noncomputable section
variable {P k T : Type} [Field P] [Field k] [Group T] [TopologicalSpace P]
    [IsTopologicalRing P] [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) [IsLocalRing D.O] (nc : c ≠ 0)
    {a : SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)
    (cl : IsClopen (D.O : Set P)) (triv : ∀ r ∈ D.O, ψ r = 1) (half : (2:P)⁻¹ ∈ D.O)

include triv half in
theorem orbit_fourth (g : SL P) (x : P) :
    let _ := D.compact
    let y := ball k D.O cl
    ((M.unary D nc ha g y).val x)^4 = (M.unary D nc ha g y).val (2*x) := by
  let _ := D.compact
  let y := ball k D.O cl
  have supp (z : P) (h : y.val z ≠ 0) : z ∈ D.O :=
    by_contra fun off => h (ball_off D.O cl off)
  obtain ⟨r,d,h,mem,rfl⟩ := ball_iwasawa D.valuation (Units.mk0 c nc) g
  have fix := M.spherical (c := Units.mk0 c nc) D ha triv half y supp
    (ball_period D.O cl) h mem
  change M.unary D nc ha h y = y at fix
  have scale (z : P) : (y.val z)^4 = y.val (2*z) := by
    by_cases hz : z ∈ D.O
    · have two : (2:P) ∈ D.O := by simp
      rw [show y.val z = 1 from ball_on D.O cl hz,
        show y.val (2*z) = 1 from ball_on D.O cl (D.O.mul_mem two hz),one_pow]
    have off : 2*z ∉ D.O := fun h' => hz (by
      simpa only [inv_mul_cancel_left₀ (NeZero.ne (2:P))] using D.O.mul_mem half h')
    rw [show y.val z = 0 from ball_off D.O cl hz,
      show y.val (2*z) = 0 from ball_off D.O cl off,zero_pow (by decide : (4:ℕ) ≠ 0)]
  have phase (z : P) : (ψ z : k)^4 = (ψ (4*z) : k) := by
    rw [show (4:P)*z = (z+z)+(z+z) by ring,D.add,D.add,Units.val_mul,Units.val_mul]
    ring
  change ((M.unary D nc ha _ y).val x)^4 = (M.unary D nc ha _ y).val (2*x)
  rw [map_mul,LinearEquiv.mul_apply,fix,map_mul,LinearEquiv.mul_apply,unary_upper,unary_diag,
    unary_upper,unary_diag,mul_pow,phase,scale,show 4*(r*(c*x^2)) = r*(c*(2*x)^2) by ring,
    mul_left_comm (2:P)]

include triv half in
theorem stable_fourth [CharP k 2] [IsAlgClosed k] (i : SL P →* T) :
    let _ := D.compact
    ∀ b ∈ relations i (M.unary D nc ha) (ball k D.O cl),
      (fun t => b t ^ 4) ∈ relations i (M.unary D nc ha) (ball k D.O cl) := by
  let _ := D.compact
  intro _ b hb
  exact frobenius_relations (space k P false).subtype Subtype.val_injective
    (iterateFrobeniusEquiv k 2 2) (fun x => 2*x) (M.orbit_fourth D nc ha cl triv half) hb

end
end ACSP.Sp.ThreeVariables
