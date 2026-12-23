import ACSP.WeilFourthCover

/-! Conjugation scales reflection by a character, hence fixes it
on a perfect group. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

omit [CharZero P] in
theorem Datum.perfect_reflection (D : Datum O lc φ)
    {G : Type} [Group G] [Group.IsPerfect G] (p : G →* GroupSp I P)
    (T : G →* (V ≃ₗ[k] V))
    (cov : ∀ g v t f, T g (S lc v t f) = S lc (act (p g) v) t (T g f))
    (g : G) (f : V) : reflect (T g f) = T g (reflect f) := by
  have rr (y : V) : reflect (reflect y) = y := by
    apply Subtype.ext
    funext x
    rw [reflect_val,reflect_val,neg_neg]
  have scale (u : G) : ∃ z : k, ∀ y : V, reflect (T u y) = z • T u (reflect y) := by
    let H := (T u).symm.toLinearMap.comp (reflect.comp ((T u).toLinearMap.comp reflect))
    have commute (m : Vec I P) (t : P) (y : V) :
        H (S lc m t y) = S lc m t (H y) := by
      apply (T u).injective
      change T u ((T u).symm (reflect (T u (reflect (S lc m t y))))) = _
      rw [LinearEquiv.apply_symm_apply,cov]
      change _ = S lc (act (p u) m) t (T u ((T u).symm (reflect (T u (reflect y)))))
      have neg : reflect (S lc m t y) = S lc (-m) t (reflect y) := by
        simpa only [neg_neg] using reflect_op (lc := lc) (-m) t y
      rw [neg,cov,show act (p u) (-m) = -act (p u) m from mulVec_neg _ _,reflect_op,
        LinearEquiv.apply_symm_apply]
    obtain ⟨z,hz⟩ := scalar lc D.nt H commute φ D.ball.one
    refine ⟨z,fun y => ?_⟩
    have e := congrArg (T u) (hz (reflect y))
    simpa only [H,LinearMap.comp_apply,LinearEquiv.coe_coe,rr,LinearEquiv.apply_symm_apply,
      map_smul] using e
  choose r hr using scale
  have nz : φ ≠ 0 := fun h => zero_ne_one (h ▸ D.ball.one)
  let μ : G →* k := {
    toFun := r
    map_one' := by
      apply (smul_left_inj nz).mp
      have e := (hr 1 φ).symm
      rw [map_one,D.even_ball] at e
      rw [one_smul]
      change r 1 • φ = reflect φ at e
      rwa [D.even_ball] at e
    map_mul' u v := by
      apply (smul_left_inj ((T (u*v)).map_ne_zero_iff.mpr nz)).mp
      have e := hr (u*v) φ
      rw [D.even_ball,map_mul,LinearEquiv.mul_apply,hr,hr,D.even_ball,map_smul,smul_smul] at e
      rw [map_mul,LinearEquiv.mul_apply]
      exact e.symm }
  have e : μ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker μ.toHomUnits Group.IsPerfect.mem_commutator
  have one : r g = 1 := congrArg Units.val e
  rw [hr,one,one_smul]

end
end ACSP.Sp.Parameter
