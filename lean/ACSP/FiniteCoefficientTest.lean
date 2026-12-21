import ACSP.BettiSeparation

/-! # The exact obstruction to separating by a finite sum of pullbacks

Failure is equivalent to the given function being a coefficient
of the given vector in the tower, with an arbitrary algebraic linear
functional. No admissibility or injectivity assumption is needed.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem
open Filter Weil Generation
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I


variable {q : ℕ} (x : B q) {J : Type} [Fintype J] (a : J → GroupAt ℚ_[t] I) (c : J → k)

theorem relation_iff :
    ∑ j, c j • S.rep (a j) (S.inc q x) = 0 ↔
    ∃ n, ∃ h : ∀ j, Admits n q (a j), ∑ j, c j • S.pull (h j) x = 0 := by
  constructor
  · intro zero
    have common : ∀ᶠ n : ℕ in atTop, ∀ j, Admits n q (a j) :=
      eventually_all.mpr fun j => Admits.deep q (a j)
    obtain ⟨n,h⟩ := common.exists
    have e : S.inc n (∑ j, c j • S.pull (h j) x) = 0 := by
      rw [map_sum]
      simp only [map_smul,← S.apply_inc]
      exact zero
    obtain ⟨m,le,kill⟩ := (S.inc_zero _ e).exists
    let hm (j : J) : Admits m q (a j) := fun g hg => h j g (full_anti le hg)
    refine ⟨m,hm,Eq.trans ?_ kill⟩
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    exact congrArg (fun y => c j • y)
      (S.comp (h j) (Admits.refine le) (hm j) (one_mul _) x).symm
  rintro ⟨n,h,zero⟩
  have e := congrArg (S.inc n) zero
  rw [map_sum,map_zero] at e
  simp only [map_smul,← S.apply_inc] at e
  exact e

theorem not_separated_iff (f : (G) → k) :
    ¬ S.separates q x f ↔ ∃ L : S.Limit →ₗ[k] k, ∀ g, L (S.rep g (S.inc q x)) = f g := by
  constructor
  · intro no
    let p := Finsupp.linearCombination k (fun g => S.rep g (S.inc q x))
    let u := Finsupp.linearCombination k f
    have kill (w : (G) →₀ k) (hw : p w = 0) : u w = 0 := by
      let b : w.support → G := fun j => j.val
      let r : w.support → k := fun j => w j.val
      have z : ∑ j, r j • S.rep (b j) (S.inc q x) = 0 := by
        rw [show p w = _ from Finsupp.linearCombination_apply _ _,Finsupp.sum,
          ← Finset.sum_attach] at hw
        exact hw
      obtain ⟨n,h,e⟩ := (S.relation_iff x b r).mp z
      by_contra bad
      apply no
      refine ⟨w.support,inferInstance,b,r,n,h,e,1,?_⟩
      rw [show u w = _ from Finsupp.linearCombination_apply _ _,Finsupp.sum,
        ← Finset.sum_attach] at bad
      simp only [one_mul]
      exact bad
    obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (by rintro ⟨_,w,rfl⟩; exact ⟨w,rfl⟩))
    obtain ⟨L,hL⟩ := (u.comp s).exists_extend
    have eq (w : (G) →₀ k) : L (p w) = u w := by
      have e : p (s (p.rangeRestrict w)) = p w :=
        congrArg Subtype.val (DFunLike.congr_fun hs (p.rangeRestrict w))
      have r := kill (s (p.rangeRestrict w) - w) (by rw [map_sub,e,sub_self])
      rw [map_sub] at r
      exact (DFunLike.congr_fun hL (p.rangeRestrict w)).trans (sub_eq_zero.mp r)
    refine ⟨L,fun g => ?_⟩
    simpa [p,u] using eq (Finsupp.single g 1)
  rintro ⟨L,hL⟩ ⟨J,_,b,r,n,h,e,g,ne⟩
  have z := (S.relation_iff x b r).mpr ⟨n,h,e⟩
  have w := congrArg (fun v => L (S.rep g v)) z
  apply ne
  simp only [map_sum,map_smul,map_zero,← LinearEquiv.mul_apply,← map_mul,hL,smul_eq_mul] at w
  exact w

end
end ACSP.Picard.Sim.Ball.PullSystem
