import ACSP.WeilBallLine

/-! For the covering group, local constancy on the basic vector
implies local constancy on all vectors. Only continuity of the
projection is needed at this stage. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

open Filter Topology

theorem Datum.smooth_of_ball (D : Datum O lc φ) (i : I)
    {G : Type} [Group G] [TopologicalSpace G] (p : G →* GroupSp I P)
    (T : G →* (V ≃ₗ[k] V))
    (cov : ∀ g v t f, T g (S lc v t f) = S lc (act (p g) v) t (T g f))
    (cp : Continuous p) (first : IsLocallyConstant (fun g => T g φ))
    (f : V) : IsLocallyConstant (fun g => T g f) := by
  have mem : f ∈ Submodule.span k (Set.range fun m => op lc m φ) :=
    D.cyclic_ball.symm ▸ Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m,rfl⟩ := hy
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have c : Continuous (fun h => act ((p g)⁻¹ * p h) m) :=
      (continuous_subtype_val.comp (continuous_const.mul cp)).matrix_mulVec continuous_const
    filter_upwards [first.eventually_eq g,
      ((D.ball.orbit i D.sd D.half lc).comp_continuous c).eventually_eq g] with h e a
    change op lc (act ((p g)⁻¹ * p h) m) φ = op lc (act ((p g)⁻¹ * p g) m) φ at a
    rw [inv_mul_cancel,act_one] at a
    have b := congrArg (T g) a
    unfold op at b ⊢
    rw [cov,← act_mul,mul_inv_cancel_left] at b
    rw [cov,e]
    exact b
  | zero => simpa only [map_zero] using! (IsLocallyConstant.const (X := G) (0 : Test k I P))
  | add a b _ _ ha hb => simpa only [map_add] using! ha.add hb
  | smul a b _ hb => simpa only [map_smul] using! hb.comp (a • ·)

end
end ACSP.Sp.Parameter

