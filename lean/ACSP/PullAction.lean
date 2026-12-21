import ACSP.PullSystem

/-!
# Smooth action on the direct limit

Each class comes from a finite level. The corresponding principal
subgroup fixes it, and general translations can be evaluated using
any sufficiently deep level.
-/
namespace ACSP.Picard.Sim.Ball
open Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] {n m q : ℕ}
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {a b c : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
namespace PullSystem
variable (S : PullSystem t I k A)
variable [Finite I]

def translate (a : G) (q : ℕ) : A q →ₗ[k] S.Limit :=
  let h := (Admits.deep q a).exists
  (S.inc h.choose).comp (S.pull h.choose_spec)

theorem translate_eq (h : Admits n q a) (x : A q) :
    S.translate a q x = S.inc n (S.pull h x) :=
  S.same (Admits.deep q a).exists.choose_spec h x

theorem consistent (a : G) (q n : ℕ) (e : q ≤ n) (x : A q) :
    S.translate a n (S.res q n e x) = S.translate a q x := by
  obtain ⟨m,h,j⟩ := ((Admits.deep n a).and (Admits.deep q a)).exists
  rw [S.translate_eq h,S.translate_eq j]
  exact congrArg (S.inc m) (S.comp (Admits.refine e) h j (mul_one a) x)

def action (a : G) : S.Limit →ₗ[k] S.Limit :=
  Module.DirectLimit.lift k ℕ A S.res (S.translate a) (S.consistent a)

theorem apply_inc (h : Admits n q a) (x : A q) :
    S.action a (S.inc q x) = S.inc n (S.pull h x) :=
  (Module.DirectLimit.lift_of (S.translate a) (S.consistent a) x).trans (S.translate_eq h x)

theorem fixed (ha : a ∈ fullLevel t I q) (x : A q) :
    S.action a (S.inc q x) = S.inc q x := by
  have h : Admits q q a := fun _ hg => (fullLevel t I q).mul_mem
    ((fullLevel t I q).mul_mem ((fullLevel t I q).inv_mem ha) hg) ha
  rw [S.apply_inc h,S.fix h ha]

theorem one (x : S.Limit) : S.action 1 x = x := by
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  exact S.fixed (Subgroup.one_mem _) y

theorem mul (a b : G) (x : S.Limit) : S.action (a*b) x = S.action a (S.action b x) := by
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨n,h⟩ := (Admits.deep q b).exists
  obtain ⟨m,j⟩ := (Admits.deep n a).exists
  change S.action _ (S.inc q y) = S.action _ (S.action _ (S.inc q y))
  rw [S.apply_inc h,S.apply_inc j,S.apply_inc (h.comp j),S.comp h j (h.comp j) rfl]

def rep : G →* S.Limit ≃ₗ[k] S.Limit where
  toFun a := {
    __ := S.action a
    invFun := S.action a⁻¹
    left_inv := fun x => by change S.action _ (S.action _ x) = x; rw [← S.mul,inv_mul_cancel,S.one]
    right_inv := fun x => by change S.action _ (S.action _ x) = x; rw [← S.mul,mul_inv_cancel,S.one] }
  map_one' := LinearEquiv.ext S.one
  map_mul' a b := LinearEquiv.ext (S.mul a b)

theorem smooth : Smooth S.rep := by
  intro x
  obtain ⟨q,y,rfl⟩ := Module.DirectLimit.exists_of x
  exact smooth_of_fixed (μ := S.rep) (U := fullLevel t I q) (full_open q)
    (fun _ h => S.fixed h y)

end PullSystem
end
end ACSP.Picard.Sim.Ball
