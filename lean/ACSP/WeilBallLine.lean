import ACSP.WeilFourthCover

/-! An integral symplectic element acts on the line of the basic
vector. On a perfect group its eigenvalue is a fourth root of unity. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

open RankOne

theorem Datum.ball_line (D : Datum O lc φ) {g : GroupSp I P} (T : V ≃ₗ[k] V)
    (cov : ∀ v t f, T (S lc v t f) = S lc (act g v) t (T f))
    (int : ∀ i j, g.val i j ∈ O) : ∃ a : k, T φ = a • φ := by
  have fix : Theta.Fixed (lattice O) (op lc) (T φ) := by
    intro m hm
    have e := congrArg T (D.sd.fixed lc D.half D.ball _ (lattice_inv int m hm))
    unfold op at e ⊢
    rwa [cov,← act_mul,mul_inv_cancel,act_one] at e
  obtain ⟨U,⟨eq,hu⟩,_⟩ := D.sd.intertwiner lc D.half D.ball D.nt (law lc) fix
  have comm (v : Vec I P) (t : P) (f : V) : U (S lc v t f) = S lc v t (U f) := by
    rw [center_factor v t f,center_factor v t (U f),map_smul,hu]
  obtain ⟨z,hz⟩ := scalar lc D.nt U comm φ D.ball.one
  exact ⟨z,eq.symm.trans (hz φ)⟩

theorem Datum.line_fourth (D : Datum O lc φ) (sol : ∃ a b : O, a^2 + b^2 = -1)
    {G : Type} [Group G] [Group.IsPerfect G] (p : G →* GroupSp I P)
    (T : G →* Test k I P ≃ₗ[k] Test k I P)
    (cov : ∀ g v t f, T g (S lc v t f) = S lc (act (p g) v) t (T g f))
    (g : G) (z : k) (scale : T g φ = z • φ) : z ^ 4 = 1 := by
  obtain ⟨a,b,eq⟩ := sol
  have norm : a.val ^ 2 + b.val ^ 2 = -1 := by
    simpa using congrArg O.subtype eq
  have nz : φ ≠ 0 := fun h => zero_ne_one (h ▸ D.ball.one)
  refine Theta.fourth_power (reversal_phase a.property b.property norm) (law lc)
    D.sd.separates (D.sd.fixed lc D.half D.ball) nz D.cyclic_ball
    (fun _ => O.zero_mem) ?_ ?_ T (fun u => act (p u)) (fun u => reversal_act (p u))
    (fun u v => cov u v 0) Group.IsPerfect.mem_commutator z scale
  · intro x
    simp [phase,form_zero_r]
  · intro x
    simp [phase,form_zero]

end
end ACSP.Sp.Parameter
