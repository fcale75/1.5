import ACSP.SymmetricLifts

/-! # Symmetric lifts of odd order

A symmetric lift of a point killed by p has p-th power a scalar
equal to its own inverse. Raising the lift to p+1 removes this
ambiguity without changing its image.
-/
namespace ACSP.Inversion.ThetaExtension.Symmetry
noncomputable section
variable {k T K : Type} [Field k] [Group T] [Group K] {E : ThetaExtension k T K}
    (S : E.Symmetry) {p : ℕ}

theorem odd_unique (odd : Odd p) {x y : T} (proj : E.q x = E.q y)
    (sx : S.s x = x⁻¹) (sy : S.s y = y⁻¹) (px : x^p = 1) (py : y^p = 1) :
    x = y := by
  obtain ⟨c,rfl⟩ := E.compare proj
  have h := S.rescale y c
  rw [sx,inv_mul_cancel,sy,inv_mul_cancel,mul_one] at h
  rw [(E.central c y).mul_pow,py,mul_one] at px
  obtain ⟨n,rfl⟩ := odd
  rw [pow_succ,pow_mul,← map_pow,← h,one_pow,one_mul] at px
  rw [px,one_mul]

variable [IsAlgClosed k] (odd : Odd p) (kill : ∀ a : K, a^p = 1)

include odd in
theorem odd_exists (a : K) (ha : a^p = 1) :
    ∃ x : T, E.q x = a ∧ S.s x = x⁻¹ ∧ x^p = 1 := by
  obtain ⟨x,hx,hs⟩ := S.exists_lift a
  obtain ⟨b,hb⟩ := (E.exactness (x^p)).mp (by rw [map_pow,hx,ha])
  have eq : x^p = (x^p)⁻¹ := calc
    _ = S.s (x^p) := by rw [← hb,S.fix]
    _ = _ := by rw [map_pow,hs,inv_pow]
  have sqr : (x^p)^2 = 1 := by
    rw [sq]
    exact mul_eq_one_iff_eq_inv.mpr eq
  refine ⟨x^(p+1),by rw [map_pow,hx,pow_succ,ha,one_mul],by rw [map_pow,hs,inv_pow],?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  obtain ⟨n,hn⟩ := odd
  rw [show p+1 = 2*(n+1) by omega,pow_mul,sqr,one_pow]

def oddLift (a : K) : T := (S.odd_exists odd a (kill a)).choose

theorem odd_spec (a : K) : E.q (S.oddLift odd kill a) = a ∧
    S.s (S.oddLift odd kill a) = (S.oddLift odd kill a)⁻¹ ∧ (S.oddLift odd kill a)^p = 1 :=
  (S.odd_exists odd a (kill a)).choose_spec

theorem odd_eq {a : K} {x : T} (h : E.q x = a) (s : S.s x = x⁻¹) (z : x^p = 1) :
    x = S.oddLift odd kill a :=
  S.odd_unique odd (h.trans (S.odd_spec odd kill a).1.symm) s
    (S.odd_spec odd kill a).2.1 z (S.odd_spec odd kill a).2.2

theorem odd_transport (f : T →* T) (equiv : ∀ x, S.s (f x) = f (S.s x))
    {a b : K} (over : ∀ x, E.q x = a → E.q (f x) = b) :
    f (S.oddLift odd kill a) = S.oddLift odd kill b := by
  obtain ⟨h,g,e⟩ := S.odd_spec odd kill a
  exact S.odd_eq odd kill (over _ h) (by rw [equiv,g,map_inv]) (by rw [← map_pow,e,map_one])

end
end ACSP.Inversion.ThetaExtension.Symmetry
