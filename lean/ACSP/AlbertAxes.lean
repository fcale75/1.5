import ACSP.AlbertNondegenerate

/-! # Two orthogonal binary forms in the pure octonions -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V}


omit [IsScalarTower F V V] [SMulCommClass F V V] [FiniteDimensional F V] in
theorem trace_regular (ani : ∀ x : V, x ≠ 0 → M.norm x ≠ 0) : M.Nondegenerate := by
  intro x hx
  by_contra ne
  apply ani x ne
  have zero := hx (star x)
  have unit : M.re 1 = 1 := by
    apply mul_left_cancel₀ (two_ne_zero : (2:F) ≠ 0)
    apply smul_left_injective F (one_ne_zero : (1:V) ≠ 0)
    dsimp only
    rw [← M.trace,star_one,mul_one,two_smul]
  rwa [M.norm_eq,M.re_smul,unit,mul_one] at zero

theorem perpendicular (M : Composition F V) (dim : finrank F V = 8) (x y z : V) :
    ∃ t : V, t ≠ 0 ∧ star t = -t ∧
      (star x = -x → t*x = -(x*t)) ∧
      (star y = -y → t*y = -(y*t)) ∧
      (star z = -z → t*z = -(z*t)) := by
  let m := M.traceForm.flip
  let l := M.realPart.prod ((m x).prod ((m y).prod (m z)))
  have small : l.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [finrank_prod,dim]
  obtain ⟨t,ht,ne⟩ := (Submodule.ne_bot_iff _).mp small
  have h : (M.re t,M.re (t*x),M.re (t*y),M.re (t*z)) = (0,0,0,0) := LinearMap.mem_ker.mp ht
  simp only [Prod.mk.injEq] at h
  have pt := (M.pure_iff t).mp h.1
  have anti (v : V) (zero : M.re (t*v) = 0) (pv : star v = -v) : t*v = -(v*t) := by
    have eq := (M.pure_iff _).mp zero
    rw [star_mul,pv,pt,neg_mul_neg] at eq
    rw [eq,neg_neg]
  exact ⟨t,ne,pt,anti x h.2.1,anti y h.2.2.1,anti z h.2.2.2⟩

structure Axes (M : Composition F V) where
  p : M.Pair
  q : M.Pair
  ii : q.i * p.i = -(p.i * q.i)
  ij : q.i * p.j = -(p.j * q.i)
  ji : q.j * p.i = -(p.i * q.j)
  jj : q.j * p.j = -(p.j * q.j)
  a : p.a ≠ 0
  b : p.b ≠ 0
  c : q.a ≠ 0
  d : q.b ≠ 0

theorem axes (dim : finrank F V = 8) (ani : ∀ x : V, x ≠ 0 → M.norm x ≠ 0) :
    Nonempty (Axes M) := by
  obtain ⟨x,nx,hx,_⟩ := M.perpendicular dim 0 0 0
  obtain ⟨y,ny,hy,yx,_⟩ := M.perpendicular dim x 0 0
  obtain ⟨z,nz,hz,zx,zy,_⟩ := M.perpendicular dim x y 0
  obtain ⟨t,nt,ht,tx,ty,tz⟩ := M.perpendicular dim x y z
  exact ⟨⟨⟨x,y,hx,hy,yx hx⟩,⟨z,t,hz,ht,tz hz⟩,zx hx,zy hy,tx hx,ty hy,
    neg_ne_zero.mpr (ani x nx),neg_ne_zero.mpr (ani y ny),
    neg_ne_zero.mpr (ani z nz),neg_ne_zero.mpr (ani t nt)⟩⟩

end
end ACSP.Cayley.Composition
