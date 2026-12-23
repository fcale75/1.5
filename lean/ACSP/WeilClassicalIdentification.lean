import ACSP.WeilDoubleHomeomorphism

/-! The double cover supplied with the classical Weil action is
determined by covariance, smoothness and the action of the sign.
There is no perfectness or nonsplitting assumption on the second group. -/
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

variable [CharZero P] [ProperSpace P] [CharZero E]
    [TopologicalSpace G] [TopologicalSpace H]

theorem WeilDouble.identify [Group.IsPerfect G] (d : WeilDouble lc p T ε)
    (i : I) (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (nt : ∃ x, χ (.ofAdd x) ≠ 1) (c : Cover.DoubleCover p ε)
    (sm : ∀ x, IsLocallyConstant (fun g => T g x))
    (onto : Function.Surjective q) (ct : Continuous q) (oq : IsOpenMap q)
    (ker : ∀ h, q h = 1 ↔ h = 1 ∨ h = δ) (minus : ∀ x, U δ x = -x)
    (cov : ∀ h v t x, U h (S (ψ) v t x) = S (ψ) (act (q h) v) t (U h x))
    (sm' : ∀ x, IsLocallyConstant (fun h => U h x)) :
    ∃! f : G ≃ₜ* H, f ε = δ ∧ ∀ g, p g = q (f g) ∧ T g = U (f g) := by
  have A : Integral O := ⟨fun x => (ball x).mp,op⟩
  obtain ⟨x,bx⟩ := A.exists_ball E I
  have nx : x ≠ 0 := fun z => zero_ne_one (z ▸ bx.one)
  have neg : U δ ≠ 1 := by
    intro eq
    have eq' : -x = x := by rw [← minus,eq]; rfl
    have z : (2:E) • x = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact eq'
    exact nx ((smul_eq_zero.mp z).resolve_left two_ne_zero)
  have signed : SignedAction lc q U := by
    refine ⟨onto,?_,cov⟩
    intro h hh y
    rcases (ker h).mp hh with rfl|rfl
    · left
      rw [map_one]
      rfl
    exact Or.inr (minus y)
  have no := signed.no_section lc i ball op half nt
  have e : WeilDouble lc q U δ := by
    refine ⟨signed,?_,fun h => neg (by rw [h,map_one]),minus,ker,no⟩
    intro a b ab act
    have k : q (a*b⁻¹) = 1 := by rw [map_mul,map_inv,ab,mul_inv_cancel]
    rcases (ker _).mp k with r|r
    · exact mul_inv_eq_one.mp r
    exact (neg (by rw [← r,map_mul,map_inv,act,mul_inv_cancel])).elim
  have c' : Cover.DoubleCover q δ := ⟨ct,oq,onto,ker,fun ⟨s,_,eq⟩ => no ⟨s,eq⟩⟩
  exact d.canonical lc e nt bx.one c c' sm sm'

end
end ACSP.Sp.Parameter
