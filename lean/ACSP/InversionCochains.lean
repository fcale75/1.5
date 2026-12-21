import ACSP.AffineTrace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel

/-!
# The inversion argument on a bounded Čech complex

Choose invariant affine opens with the origin in exactly one open.
All intersections of two or more distinct opens have no fixed points.
In positive degrees the trace 1+s therefore surjects onto invariants.

For a closed invariant v in positive degree, first solve (1+s)w=v.
The error dw is closed and invariant. By descending induction we can
write dw=(1+s)z with dz=0. Since z has degree at least two the index
hypothesis gives z=dt. Replacing w by w-(1+s)t makes it closed.
-/
namespace ACSP.Inversion
noncomputable section

structure Cover (k : Type) [Field k] where
  C : ℕ → Type
  [group : ∀ n, AddCommGroup (C n)]
  [module : ∀ n, Module k (C n)]
  d : ∀ n, C n →ₗ[k] C (n+1)
  s : ∀ n, C n →ₗ[k] C n
  inv : ∀ n, Function.Involutive (s n)
  sq : ∀ n x, d (n+1) (d n x) = 0
  comm : ∀ n x, d n (s n x) = s (n+1) (d n x)
  bounded : ∃ N, ∀ i, N ≤ i → ∀ x, d i x = 0
  vanish : ∀ n, ∀ x : C (n+2), d (n+2) x = 0 → ∃ y, d (n+1) y = x
  affine : ∀ n, Nonempty (Affine (s (n+1)))
  ev : C 0 →ₗ[k] k
  invariant : ∀ x, ev (s 0 x) = ev x
  noSections : Function.Injective (d 0)

attribute [instance] Cover.group Cover.module

namespace Cover
variable {k : Type} [Field k] [CharP k 2] (D : Cover k)

theorem twice {V : Type} [AddCommGroup V] [Module k V] (x : V) :
    x + x = 0 := by
  have zero : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [← two_smul k,zero,zero_smul]

theorem closed_trace (n : ℕ) (v : D.C (n+1))
    (cl : D.d (n+1) v = 0) (fix : D.s (n+1) v = v) :
    ∃ w, D.d (n+1) w = 0 ∧ w + D.s (n+1) w = v := by
  obtain ⟨N,top⟩ := D.bounded
  suffices aux : ∀ m i : ℕ, N ≤ i+1+m → ∀ x : D.C (i+1),
      D.d (i+1) x = 0 → D.s (i+1) x = x →
      ∃ w, D.d (i+1) w = 0 ∧ w + D.s (i+1) w = x from
    aux N n (by omega) v cl fix
  intro m
  induction m with
  | zero =>
    intro i hi x _ fx
    obtain ⟨w,hw⟩ := (D.affine i).some.exact x fx
    exact ⟨w,top (i+1) hi w,hw⟩
  | succ m ih =>
    intro i hi x dx fx
    obtain ⟨w,hw⟩ := (D.affine i).some.exact x fx
    have error : D.s (i+2) (D.d (i+1) w) = D.d (i+1) w := by
      have h := congrArg (D.d (i+1)) hw
      rw [map_add,D.comm,dx] at h
      exact add_left_cancel (h.trans (twice (k := k) (D.d (i+1) w)).symm)
    obtain ⟨z,dz,hz⟩ := ih (i+1) (by omega) (D.d (i+1) w) (D.sq (i+1) w) error
    obtain ⟨t,ht⟩ := D.vanish i z dz
    refine ⟨w - (t + D.s (i+1) t),?_,?_⟩
    · rw [map_sub,map_add,D.comm,ht,hz,sub_self]
    · rw [map_sub,map_add,D.inv (i+1),add_comm (D.s (i+1) t) t,
        sub_add_sub_comm,twice (k := k),sub_zero,hw]

theorem lift_section (a : D.C 0) (fix : D.s 0 a = a) :
    ∃ w : D.C 1, D.d 1 w = 0 ∧ D.s 1 w - w = D.d 0 a := by
  obtain ⟨w,dw,e⟩ := D.closed_trace 0 (D.d 0 a) (D.sq 0 a)
    (by rw [← D.comm,fix])
  have neg : -w = w := neg_eq_of_add_eq_zero_left (twice (k := k) w)
  exact ⟨w,dw,by rw [sub_eq_add_neg,neg,add_comm,e]⟩

end Cover
end
end ACSP.Inversion
