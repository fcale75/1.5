import ACSP.WeilCommonAction

/-! The symplectic element and the action on test functions determine
the lift. Matching these two pieces of data gives an isomorphism. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G]
set_option maxHeartbeats 1200000
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}
variable {H : Type} [Group H] {q : H →* GroupSp I P}
    {U : H →* (Test E I P ≃ₗ[E] Test E I P)} {ε : G} {δ : H}

theorem WeilDouble.isomorphism [Group.IsPerfect G] (d : WeilDouble lc p T ε)
    (e : WeilDouble lc q U δ) (nt : ∃ x, χ (.ofAdd x) ≠ 1) (one : φ.val 0 = 1) :
    ∃ f : G ≃* H, f ε = δ ∧ ∀ g, p g = q (f g) ∧ T g = U (f g) := by
  choose f hp ht using d.matching lc e nt one
  have mul (a b : G) : f (a*b) = f a * f b := by
    apply e.faithful
    · rw [← hp,map_mul,map_mul,hp a,hp b]
    rw [← ht,map_mul,map_mul,ht a,ht b]
  have inj : Function.Injective f := by
    intro a b eq
    apply d.faithful
    · rw [hp,hp b,eq]
    rw [ht,ht b,eq]
  have neg : f ε = δ := by
    apply e.faithful
    · rw [← hp,(d.kernel ε).mpr (Or.inr rfl),(e.kernel δ).mpr (Or.inr rfl)]
    rw [← ht]
    exact LinearEquiv.ext fun x => (d.minus x).trans (e.minus x).symm
  have sur : Function.Surjective f := by
    intro h
    obtain ⟨g,hg⟩ := d.onto (q h)
    have ker : q (h*(f g)⁻¹) = 1 := by rw [map_mul,map_inv,← hp,hg,mul_inv_cancel]
    rcases (e.kernel _).mp ker with a|a
    · exact ⟨g,(mul_inv_eq_one.mp a).symm⟩
    exact ⟨ε*g,by rw [mul,neg,← a,inv_mul_cancel_right]⟩
  let m := MonoidHom.mk' f mul
  exact ⟨MulEquiv.ofBijective m ⟨inj,sur⟩,neg,fun g => ⟨hp g,ht g⟩⟩

end
end ACSP.Sp.Parameter
