import ACSP.QuotientLimit

/-! # A levelwise injection respecting right translations induces an
equivariant injection on the direct limit of cohomology. -/
namespace ACSP.Picard.Sim.Ball
open Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
variable {A B : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]

theorem limit_injection [Finite I] (S : PullSystem t I k A) (T : PullSystem t I k B)
    (f : ∀ q, A q →ₗ[k] B q) (inj : ∀ q, Function.Injective (f q))
    (compat : ∀ {n q : ℕ} {a : G} (h : Admits n q a) x,
      f n (S.pull h x) = T.pull h (f q x)) :
    ∃ F : S.Limit →ₗ[k] T.Limit, Function.Injective F ∧
      ∀ a x, F (S.rep a x) = T.rep a (F x) := by
  let j (q : ℕ) := (T.inc q).comp (f q)
  have res (q n : ℕ) (h : q ≤ n) (x : A q) :
      j n (S.res q n h x) = j q x := by
    change T.inc n (f n (S.pull (Admits.refine h) x)) = T.inc q (f q x)
    rw [compat]
    exact T.inc_res h _
  let F := Module.DirectLimit.lift k ℕ A S.res j res
  have inc (q : ℕ) (x : A q) : F (S.inc q x) = T.inc q (f q x) :=
    Module.DirectLimit.lift_of j res x
  refine ⟨F,?_,?_⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
    change F (S.inc q y) = 0 at hx
    rw [inc] at hx
    obtain ⟨n,h,e⟩ := (T.inc_zero _ hx).exists
    have hy : S.res q n h y = 0 :=
      inj n ((compat (Admits.refine h) y).trans (e.trans (map_zero _).symm))
    change S.inc q y = 0
    rw [← S.inc_res h,hy,map_zero]
  intro a x
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨n,h⟩ := (Admits.deep q a).exists
  change F (S.action a (S.inc q y)) = T.action a (F (S.inc q y))
  rw [S.apply_inc h,inc,compat,inc,T.apply_inc h]

end
end ACSP.Picard.Sim.Ball
