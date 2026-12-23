import ACSP.WeilOriginModTwo

/-! Passing from fourth roots to signs in residue characteristic two. -/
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

theorem Datum.perfect_sign
    (D : Datum O (ψ) φ) (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1)
    (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V))
    (onto : Function.Surjective p)
    (cov : ∀ g v t f, T g (S (ψ) v t f) = S (ψ) (act (p g) v) t (T g f))
    (four : ∀ g, p g = 1 → ∃ z : E, z ^ 4 = 1 ∧ ∀ f, T g f = z • f) :
    SignedAction lc p T := by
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
  refine ⟨onto,?_,cov⟩
  intro g hg f
  obtain ⟨z,hz,scale⟩ := four g hg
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
    exact one_smul E f
  · right
    rw [h]
    exact neg_one_smul E f

theorem Datum.signed_cover
    (D : Datum O (ψ) φ) (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1)
    (i : I) (sol : ∃ a b : O, a^2 + b^2 = -1) :
    ∃ (G : Type) (_ : Group G) (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V)),
      Group.IsPerfect G ∧ SignedAction lc p T := by
  obtain ⟨H,inst,q,T,perf,onto,cov,four⟩ := D.fourth_cover i sol
  exact ⟨H,inst,q,T,perf,D.perfect_sign lc nt q T onto cov four⟩

end
end ACSP.Sp.Parameter
