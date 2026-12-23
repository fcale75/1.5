import ACSP.HurwitzMovingShear

/-! # Both nontrivial cubic eigenspaces contain vectors moved by elements of order p -/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine FiniteModel Sp Matrix
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]
    {p : ℕ} [Fact p.Prime] (C : CentralQuotient (ZMod p) G)
variable [CharP k 2] (R : Reduction N G)

def Moves (p : ℕ) (t : k) : Prop :=
  ∃ (g : G) (x : Space k N), g^p = 1 ∧ operator (R.full k) x = t • x ∧ onLevel R k g x ≠ x

include C in
theorem moves (t : k) (root : t^2+t+1 = 0)
    (big : 1 < finrank k (R.piece t)) : Moves R p t := by
  have nt : ¬ ∀ (g : G) (x : R.piece t), R.onPiece t g x = x := by
    intro all
    have e : R.fixed t = ⊤ := top_unique fun x _ g => all g x
    have d := R.fixed_line t root
    rw [e,finrank_top] at d
    omega
  obtain ⟨g,x,pow,m⟩ := moving_element (V := ↥(R.piece t)) (k := k) C (R.onPiece t) nt
  exact ⟨g,x.val,pow,mem_eigenspace_iff.mp x.property,fun h => m (Subtype.ext h)⟩

def CubicMotion (p : ℕ) (k : Type) [Field k] : Prop :=
  ∃ t s : k, t ≠ s ∧ Moves R p t ∧ Moves R p s

include C in
theorem cubic_motion (t : k) (root : t^2+t+1 = 0)
    (a : 1 < finrank k (R.piece t)) (b : 1 < finrank k (R.piece (t^2))) :
    CubicMotion R p k := by
  refine ⟨t,t^2,?_,moves C R t root a,moves C R _ (other_root t root) b⟩
  intro e
  have h := root_sum t root
  rw [← e,CharTwo.add_self_eq_zero] at h
  exact zero_ne_one h

end
end ACSP.Hurwitz.LevelSpace
