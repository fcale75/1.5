import ACSP.OddDenominators

/-!
# Rational actions from finite pullbacks

At level j, the pullback by [a]g⁻¹ takes values in level aj.
Composition and the rule for [a] give independence of both a and j.
The spaces here are subspaces of the direct limit.
-/
namespace ACSP.Inversion
noncomputable section

variable {k Z Γ : Type} [Field k] [AddCommGroup Z] [Module k Z] [Group Γ]

structure Denominators (Γ : Type) [Group Γ] where
  valid : Γ → OddIndex → Prop
  exists_valid : ∀ g, ∃ a, valid g a
  one : ∀ a, valid 1 a
  mul : ∀ {g h a b}, valid g a → valid h b → valid (g*h) (a*b)

structure OddPullbacks (V : OddIndex → Submodule k Z) (D : Denominators Γ) where
  cover : ∀ z, ∃ j, z ∈ V j
  pull : ∀ g a, D.valid g a → ∀ j, V j →ₗ[k] Z
  maps : ∀ g a ha j x, pull g a ha j x ∈ V (a*j)
  transition : ∀ a j x, pull 1 a (D.one a) j x = x.val
  comp : ∀ g h a b ha hb j x, pull (g*h) (a*b) (D.mul ha hb) j x =
    pull g a ha (b*j) ⟨pull h b hb j x,maps h b hb j x⟩

namespace OddPullbacks
variable {V : OddIndex → Submodule k Z} {D : Denominators Γ}
    (P : OddPullbacks V D) {g h : Γ} {a b j r : OddIndex}

include P in
theorem incl (e : j ≤ r) : V j ≤ V r := by
  obtain ⟨a,rfl⟩ := e
  intro z hz
  have m := P.maps 1 a (D.one a) j ⟨z,hz⟩
  rw [P.transition] at m
  exact m

theorem extend (ha : D.valid g a) (b j : OddIndex) (x : V j) (hb : D.valid g (b*a)) :
    P.pull g (b*a) hb j x = P.pull g a ha j x := by
  have e := P.comp 1 g b a (D.one b) ha j x
  rw [P.transition] at e
  simpa only [one_mul] using e

theorem denominator (ha : D.valid g a) (hb : D.valid g b) (j : OddIndex) (x : V j) :
    P.pull g a ha j x = P.pull g b hb j x := by
  have had : D.valid g (b*a) := by simpa only [one_mul] using D.mul (D.one b) ha
  have hbd : D.valid g (a*b) := by simpa only [one_mul] using D.mul (D.one a) hb
  rw [← P.extend ha b j x had, ← P.extend hb a j x hbd]
  simp only [mul_comm b a]

theorem larger (ha : D.valid g a) (e : j ≤ r) (x : V j) :
    P.pull g a ha r ⟨x.val,P.incl e x.property⟩ = P.pull g a ha j x := by
  obtain ⟨b,rfl⟩ := e
  have e := P.comp g 1 a b ha (D.one b) j x
  have h : D.valid g (b*a) := by simpa only [one_mul] using D.mul (D.one b) ha
  rw [← P.extend ha b j x h]
  simp only [mul_one,mul_comm a b] at e
  refine Eq.trans ?_ e.symm
  exact congrArg (P.pull g a ha (b*j)) (Subtype.ext (P.transition b j x).symm)

def run (g : Γ) (z : Z) : Z :=
  let d := D.exists_valid g
  let j := P.cover z
  P.pull g d.choose d.choose_spec j.choose ⟨z,j.choose_spec⟩

theorem run_eq (ha : D.valid g a) (j : OddIndex) (x : V j) :
    P.run g x.val = P.pull g a ha j x := by
  let d := D.exists_valid g
  let t := P.cover x.val
  obtain ⟨r,u,v⟩ := exists_ge_ge t.choose j
  exact (P.denominator d.choose_spec ha t.choose ⟨x.val,t.choose_spec⟩).trans
    ((P.larger ha u ⟨x.val,t.choose_spec⟩).symm.trans (P.larger ha v x))

def linear (g : Γ) : Z →ₗ[k] Z where
  toFun := P.run g
  map_add' x y := by
    obtain ⟨a,ha⟩ := D.exists_valid g
    obtain ⟨j,hx⟩ := P.cover x
    obtain ⟨r,hy⟩ := P.cover y
    obtain ⟨s,u,v⟩ := exists_ge_ge j r
    let t : V s := ⟨x,P.incl u hx⟩
    let w : V s := ⟨y,P.incl v hy⟩
    exact (P.run_eq ha s (t+w)).trans (by rw [map_add,← P.run_eq,← P.run_eq])
  map_smul' c x := by
    obtain ⟨a,ha⟩ := D.exists_valid g
    obtain ⟨j,hx⟩ := P.cover x
    let t : V j := ⟨x,hx⟩
    exact (P.run_eq ha j (c • t)).trans (by rw [map_smul,← P.run_eq]; rfl)

theorem one (x : Z) : P.linear 1 x = x := by
  obtain ⟨j,h⟩ := P.cover x
  exact (P.run_eq (D.one 1) j ⟨x,h⟩).trans (P.transition 1 j _)

theorem mul (g h : Γ) (x : Z) : P.linear (g*h) x = P.linear g (P.linear h x) := by
  obtain ⟨a,ha⟩ := D.exists_valid g
  obtain ⟨b,hb⟩ := D.exists_valid h
  obtain ⟨j,hx⟩ := P.cover x
  let t : V j := ⟨x,hx⟩
  refine (P.run_eq (D.mul ha hb) j t).trans ((P.comp g h a b ha hb j t).trans ?_)
  rw [← P.run_eq ha]
  exact congrArg (P.run g) (P.run_eq hb j t).symm

def action : Γ →* Z ≃ₗ[k] Z where
  toFun g :=
    { P.linear g with
      invFun := P.linear g⁻¹
      left_inv x := by change P.linear g⁻¹ (P.linear g x) = x; rw [← P.mul, inv_mul_cancel,P.one]
      right_inv x := by change P.linear g (P.linear g⁻¹ x) = x; rw [← P.mul, mul_inv_cancel,P.one] }
  map_one' := LinearEquiv.ext P.one
  map_mul' g h := LinearEquiv.ext (P.mul g h)

theorem action_eq (ha : D.valid g a) (j : OddIndex) (x : V j) :
    P.action g x.val = P.pull g a ha j x := P.run_eq ha j x

end OddPullbacks
end
end ACSP.Inversion
