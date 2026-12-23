import ACSP.DihedralPositiveLine

/-! # Two disjoint rational hyperplanes

If u has negative length a and y is perpendicular to u of positive
length b, take x = (1 - a/b)y + u. The common perpendicular of x and y
is contained in that of u. No norm prescription over F is needed.
-/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

variable [CharZero F]

theorem disjoint_lines (defi : B.definite) (sig : Signature H σ u a)
    (size : 2 ≤ finrank E V) :
    ∃ L₀ L₁ : Submodule E V, finrank E L₀ = 1 ∧ finrank E L₁ = 1 ∧
      PositiveOn H σ L₀ ∧ PositiveOn H σ L₁ ∧
      (∀ z, Perp H L₀ z → Perp H L₁ z → H.h z u = 0) ∧ Separated H σ L₀ L₁ := by
  have : FiniteDimensional E V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨y,ny,yu,_⟩ := H.extra_vector u (m := 0) Fin.elim0 (by omega)
  obtain ⟨b,hb⟩ := B.fixed (H.symm y y).symm
  have pos := sig.2.2.1 y ny yu b hb.symm
  obtain ⟨t,ht⟩ := large_multiple sig.2.1 pos
  let x := (ι t) • y + u
  have xx : H.h x x = ι (t^2*b + a) := by
    apply pythagoras _ _ sig.1
    · rw [H.mul,yu,mul_zero]
    · rw [H.mul_right,H.mul,← hb,B.star_scalar,← map_mul,← map_mul]
      congr 1
      ring
  obtain ⟨dx,px⟩ := positive_line B defi xx ht
  obtain ⟨dy,py⟩ := positive_line B defi hb.symm pos
  have ortho (z : V) (p : Perp H (Submodule.span E {x}) z)
      (q : Perp H (Submodule.span E {y}) z) : H.h z u = 0 := by
    have h := p x (Submodule.subset_span (Set.mem_singleton x))
    have k := q y (Submodule.subset_span (Set.mem_singleton y))
    unfold x at h
    rwa [H.add_right,H.mul_right,k,zero_mul,zero_add] at h
  refine ⟨_,_,dx,dy,px,py,ortho,?_⟩
  intro z p q c e
  by_cases nz : z = 0
  · rw [nz,zero_left] at e
    rw [(ι).injective (e.symm.trans (map_zero _).symm),map_zero]
  exact (sig.2.2.1 z nz (ortho z p q) c e).le

end
end ACSP.Hermitian.Trace
