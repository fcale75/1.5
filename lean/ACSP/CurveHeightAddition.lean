import ACSP.CurveHeightRoot

/-! # Quadratic relation between three abscissae, away from finitely many inputs -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

theorem add_quadratic {P Q : Points k} {a b c d u v : k}
    (hp : Represents P a b) (hq : Represents Q c d)
    (hs : Represents (P+Q) u v) (nd : d ≠ 0) : quadratic a b c d u v := by
  obtain ⟨r,_,rfl,rfl⟩ := hp
  obtain ⟨s,_,rfl,rfl⟩ := hq
  obtain ⟨t,_,rfl,rfl⟩ := hs
  cases Q with
  | zero => exact (nd (mul_zero s)).elim
  | some x y h =>
    let Q := Affine.Point.some x y h
    obtain ⟨w,_,l,m,n⟩ := abscissae P h
    change quadratic _ _ (s*x) (s*1) _ _
    unfold quadratic
    linear_combination r^2*s^2*t^2*((den (P+Q))^2*l + (num (P+Q))^2*n -
      (num (P+Q)*den (P+Q))*m)

variable {f g : AddMonoid.End (Points k)} {a b c d u v : k[X]} {m n : ℕ}

def OnAffine (f : AddMonoid.End (Points k)) (a b : k[X]) : Prop :=
  ∀ᶠ x : k in cofinite, ∀ y : k, ∀ h : (E k).toAffine.Nonsingular x y,
    Represents (f (Affine.Point.some x y h)) (a.eval x) (b.eval x)

def BoundedX (f : AddMonoid.End (Points k)) (n : ℕ) : Prop :=
  f = 0 ∨ ∃ a b : k[X], OnAffine f a b ∧ b ≠ 0 ∧ a.natDegree ≤ n ∧ b.natDegree ≤ n

def RationalX (f : AddMonoid.End (Points k)) : Prop :=
  f ≠ 0 → ∃ a b : k[X], OnAffine f a b ∧ IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0

variable [IsAlgClosed k]

theorem OnAffine.quadratic (h : OnAffine f a b) (j : OnAffine g c d)
    (s : OnAffine (f+g) u v) (nd : d ≠ 0) : quadratic a b c d u v := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_iff_frequently_cofinite.mpr
  apply Eventually.frequently
  filter_upwards [h,j,s,eventually_eval_ne_zero_cofinite nd] with x hp hq hs hn
  obtain ⟨y,hxy⟩ := all_x x
  change eval x _ = eval x _
  simp only [eval_add,eval_mul,eval_pow]
  exact add_quadratic (hp y hxy) (hq y hxy) (hs y hxy) hn

omit [CharP k 2] [IsAlgClosed k] in
theorem BoundedX.mono (h : BoundedX f n) (le : n ≤ m) : BoundedX f m := by
  rcases h with z|⟨a,b,eq,ne,l,r⟩
  · exact .inl z
  exact .inr ⟨a,b,eq,ne,l.trans le,r.trans le⟩

theorem BoundedX.add (h : BoundedX f n) (j : BoundedX g m)
    (rat : RationalX (f+g)) : BoundedX (f+g) (2*(n+m)) := by
  by_cases z : f = 0
  · rw [z,zero_add]
    exact j.mono (by omega)
  by_cases w : g = 0
  · rw [w,add_zero]
    exact h.mono (by omega)
  by_cases e : f+g = 0
  · exact .inl e
  obtain ⟨a,b,hf,nb,ha,hb⟩ := h.resolve_left z
  obtain ⟨c,d,hg,nd,hc,hd⟩ := j.resolve_left w
  obtain ⟨u,v,sum,cop,nu,nv⟩ := rat e
  exact .inr ⟨u,v,sum,nv,(hf.quadratic hg sum nd).degree cop nu nv nb nd ha hb hc hd⟩

end
end ACSP.Inversion.HamiltonCurve.Abscissa
