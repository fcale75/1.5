import ACSP.CurveOrdinateValues

/-! # Both coordinates of an odd multiple on the affine curve -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

open Abscissa

structure OddMap (k : Type) [Field k] [CharP k 2] (p : ℕ) where
  a : k[X]
  s : k[X]
  r : k[X]
  formula : Formula p a (s^2)
  changeY : ∀ {x y z t} (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t), p • Point.some x y h = Point.some z t g →
      r.eval x = s.eval x ^ 3 * (t+y)
  relation : r^2 + s^3*r = a^3+X^3*s^6
  degree : a.natDegree = p^2
  den : 2*s.natDegree + 1 = p^2
  bound : 2*r.natDegree < 3*p^2
  nz : s ≠ 0

variable {a b c d u v r s : k[X]}

theorem change_y {m : ℕ} (lo : Formula m c d) (mid : Formula (m+1) a (s^2))
    (pair : Pair X a (s^2) c d u v) (eq : offset X a (s^2) d u = s*r)
    {x y z t : k} (h : (E k).toAffine.Nonsingular x y)
    (g : (E k).toAffine.Nonsingular z t) (he : (m+1) • Point.some x y h = Point.some z t g) :
    r.eval x = s.eval x ^ 3 * (t+y) := by
  have top := lo.next mid pair x y h
  have prior := lo x y h
  have rep := mid x y h
  rw [show m+2 = m+1+1 from rfl,succ_nsmul,he] at top
  have sub : Point.some z t g - Point.some x y h = m • Point.some x y h := by
    rw [← he,succ_nsmul,add_sub_cancel_right]
  rw [← sub] at prior
  rw [he] at rep
  have e : Pair x (a.eval x) ((s^2).eval x) (c.eval x) (d.eval x) (u.eval x) (v.eval x) := by
    obtain ⟨l,m',r'⟩ := pair
    simpa only [Pair,eval_add,eval_pow,eval_mul,eval_X] using And.intro (congrArg (eval x) l)
      (And.intro (congrArg (eval x) m') (congrArg (eval x) r'))
  have val := offset_value h g e rep prior top
  have q := congrArg (eval x) eq
  simp only [offset,eval_add,eval_mul,eval_X] at q val
  rw [q,eval_pow] at val
  obtain ⟨j,nj,_,hj⟩ := rep
  rw [eval_pow,den,mul_one] at hj
  have ne : s.eval x ≠ 0 := fun e => nj (by rw [← hj,e,zero_pow (by decide)])
  apply mul_left_cancel₀ ne
  rw [val]
  ring

theorem odd_map [IsAlgClosed k] {m : ℕ} (pos : 0 < m) (odd : Odd (m+1)) :
    Nonempty (OddMap k (m+1)) := by
  let L := Multiple.of_pos k m pos
  let A := Multiple.of_pos k (m+1) (Nat.succ_pos _)
  obtain ⟨u,v,pair⟩ := L.formula.next_pair A.formula (Nat.zero_lt_of_lt L.proper)
  obtain ⟨s,hs,deg,nz⟩ := square_denominator A odd
  have form := A.formula
  rw [hs] at pair form
  obtain ⟨r,eq,rel⟩ := offset_divide nz (offset_eq pair)
  exact ⟨A.top,s,r,form,fun h g => change_y L.formula form pair eq h g,rel,A.degree,deg,
    offset_degree A.degree deg rel,nz⟩

end
end ACSP.Inversion.HamiltonCurve.Pole
