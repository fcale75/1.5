import ACSP.WeilBallLine
import ACSP.WeilDoubleImage

/-! Over an integral symplectic element the two operators act
on the basic vector by opposite signs. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G] [Group.IsPerfect G]
set_option maxHeartbeats 1200000
variable [CharZero E] [CharP (ResidueField (Hecke.integers E)) 2]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc

theorem Datum.integral_sign
    (D : Datum O (ψ) φ) (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1)
    (sol : ∃ a b : O, a^2 + b^2 = -1)
    (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V))
    (cov : ∀ g v t f, T g (S (ψ) v t f) = S (ψ) (act (p g) v) t (T g f))
    (g : G) (int : ∀ a b, (p g).val a b ∈ O) :
    T g φ = φ ∨ T g φ = -φ := by
  have nz : φ ≠ 0 := fun h => zero_ne_one (h ▸ D.ball.one)
  have iso : ∀ u f, maximum (T u f) = maximum f := by
    refine perfect_multiplier (MonoidHom.id G) Function.surjective_id maximum φ
      (maximum_pos nz).ne' (fun u => T u) (fun f => by rw [map_one]; rfl)
      (fun u v y => by rw [map_mul,LinearEquiv.mul_apply])
      (fun u => norm_multiplier lc nt (T u) (p u) (fun m => cov u m 0) φ nz) ?_
    intro u e
    change u = 1 at e
    rw [e,map_one]
    rfl
  obtain ⟨z,scale⟩ := D.ball_line (T g) (cov g) int
  have hz := D.line_fourth sol p T cov g z scale
  obtain ⟨r,hr,two⟩ := D.origin_mod_two T iso (D.perfect_reflection p T cov) g
  rw [scale,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,D.ball.one,mul_one] at hr
  have fourR : r^4 = 1 := by
    apply Subtype.ext
    change (algebraMap (R) E) (r^4) = (algebraMap (R) E) 1
    rw [map_pow,map_one]
    exact (congrArg (fun x => x ^ 4) hr).trans hz
  rw [scale,← hr]
  rcases Theta.fourth_sign r fourR two with h|h
  · left
    rw [h]
    exact one_smul E φ
  · right
    rw [h]
    exact neg_one_smul E φ

end
end ACSP.Sp.Parameter
