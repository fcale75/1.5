import ACSP.WeilReversingPair
import ACSP.ThetaFourthPower
import ACSP.WeilNormalized

/-! Over a local field admitting an integral solution to a²+b² = -1,
the kernel on the derived subgroup already acts by fourth roots of unity. -/
namespace ACSP.Sp.Parameter
open Matrix Weil RankOne
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

theorem Datum.scalar_fourth (D : Datum O lc φ) (sol : ∃ a b : O, a^2 + b^2 = -1)
    {G : Type} [Group G] (p : G →* GroupSp I P)
    (T : G →* Test k I P ≃ₗ[k] Test k I P)
    (cov : ∀ g v t f, T g (S lc v t f) = S lc (act (p g) v) t (T g f))
    {g : G} (hg : g ∈ commutator G) (ker : p g = 1) :
    ∃ z : k, z ^ 4 = 1 ∧ ∀ f, T g f = z • f := by
  obtain ⟨a,b,eq⟩ := sol
  have norm : a.val ^ 2 + b.val ^ 2 = -1 := by
    simpa using congrArg O.subtype eq
  have comm (v : Vec I P) (t : P) (f : Test k I P) :
      T g (S lc v t f) = S lc v t (T g f) := by rw [cov,ker,act_one]
  obtain ⟨z,hz⟩ := scalar lc D.nt (T g).toLinearMap comm φ D.ball.one
  have nz : φ ≠ 0 := fun h => zero_ne_one (h ▸ D.ball.one)
  refine ⟨z,?_,hz⟩
  refine Theta.fourth_power (reversal_phase a.property b.property norm) (law lc)
    D.sd.separates (D.sd.fixed lc D.half D.ball) nz D.cyclic_ball
    (fun _ => O.zero_mem) ?_ ?_ T (fun u => act (p u)) (fun u => reversal_act (p u))
    (fun u v => cov u v 0) hg z (hz φ)
  · intro x
    simp [phase,form_zero_r]
  · intro x
    simp [phase,form_zero]

end
end ACSP.Sp.Parameter
