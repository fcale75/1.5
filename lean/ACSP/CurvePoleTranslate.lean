import ACSP.CurvePoleCancel
import ACSP.CurvePoleSlope
import ACSP.CurvePoleTopTerm

/-! # Translating a section, including the exceptional fibers -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k} {j H : R k}

theorem divide_order (nj : j ≠ 0) (degree : order j = n) (pos : 0 < n)
    {v w : R k} (div : v = j * w) (bd : order v ≤ 2*n) :
    order w ≤ n ∧ (order w < n ↔ order v < 2*n) := by
  by_cases z : w = 0
  · rw [div,z,mul_zero,order_zero]
    omega
  rw [div,order_mul nj z,degree] at bd ⊢
  omega

theorem translate (h : (E k).toAffine.Nonsingular a b)
    (hj : idealAt a b ^ n = Ideal.span {j}) (nj : j ≠ 0)
    (e : dx a ^ n = j * H) (pos : 0 < n) (z : Space k n) :
    ∃ w : Space k n,
      (vanishes w 0 ↔ vanishes z (.some a b h)) ∧
      (vanishes w (-Point.some a b h) ↔ vanishes z 0) ∧
      ∀ {x y} (p : (E k).toAffine.Nonsingular x y),
        ¬(x = a ∧ y = (E k).toAffine.negY a b) →
        let l := (E k).toAffine.slope x a y b
        read w x y = value p H * read z ((E k).toAffine.addX x a l)
          ((E k).toAffine.addY x a y l) := by
  obtain ⟨c,⟨N,mem,lead,top,cross,ev⟩,hc⟩ := Transfer.sectionData h z pos
  rw [hj,Ideal.mem_span_singleton] at mem
  obtain ⟨v,div⟩ := mem
  obtain ⟨A,B,rfl⟩ := represent v
  obtain ⟨bd,lt⟩ := divide_order nj (order_generator h hj) pos div lead.bound
  rw [order_expr] at bd lt
  refine ⟨make A B bd,lt.trans (lead.drop pos),?_,?_⟩
  · let q := (Affine.nonsingular_neg ..).mpr h
    have nz := generator_nonzero hj q (by rw [Shift.negative]; grind)
    rw [Point.neg_some,← hc,← top,div,map_mul,mul_eq_zero,or_iff_right nz,value_expr]
    rfl
  · intro x y p ne l
    obtain ⟨r,t,rt,nr,m⟩ := slope_fraction h p ne
    have eq := congrArg (value p) (cancellation nj e div (cross _ _ rt))
    rw [map_mul,map_mul,map_pow,value_expr,ev p r t _ m,mul_left_comm (value p H)] at eq
    obtain ⟨sx,sy⟩ := slope_add h p ne
    dsimp only [l]
    rw [sx,sy]
    exact mul_left_cancel₀ (pow_ne_zero n nr) eq

end
end ACSP.Inversion.HamiltonCurve.Pole
