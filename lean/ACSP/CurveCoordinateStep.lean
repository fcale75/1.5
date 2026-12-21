import ACSP.CurveSplitPolynomial

/-! # A new section at each pole order greater than one -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
set_option maxHeartbeats 320000

namespace CoordinateSections
variable [IsAlgClosed k] (D : CoordinateSections k V)

def model (n : ℕ) : Prop :=
  ∃ e : V n ≃ₗ[k] Space k n, (∀ s, D.reads s (e s)) ∧
    ∀ s, vanishes (e s) 0 ↔ D.val n 0 s = 0

theorem reads.unique {s : V n} {z w : Space k n}
    (r : D.reads s z) (h : D.reads s w) : z = w :=
  determined ∅ fun x _ y g => (r x y g).symm.trans (h x y g)

omit [IsAlgClosed k] in
theorem reads.pad {s : V n} {z : Space k n}
    (r : D.reads s z) (pos : 0 < n) : D.reads (D.pad n s) (widen z) := by
  intro x y g
  rw [D.regular n pos _ (Affine.Point.some_ne_zero g),r x y g,read_widen _ g]

theorem next_pole (pos : 0 < n) (h : D.model n) :
    ∃ (t : V (n+1)) (z : Space k (n+1)), D.reads t z ∧
      ¬ vanishes z 0 ∧ D.val (n+1) 0 t ≠ 0 := by
  obtain ⟨e,he,_⟩ := h
  obtain ⟨t,z,r,d⟩ := D.exact_pole (n := n+1) (by omega)
  have nz : ¬ vanishes z 0 := by
    rw [Affine.Point.zero_def,vanishes]
    exact not_lt.mpr d.ge
  refine ⟨t,z,r,nz,?_⟩
  intro ht
  obtain ⟨s,rfl⟩ := (D.kernel n pos t).mp ht
  have eq := reads.unique D r (reads.pad D (he s) pos)
  rw [eq] at nz
  exact nz (widen_near (e s))

theorem split_at_origin (pos : 0 < n) (h : D.model n)
    {t : V (n+1)} (ht : D.val (n+1) 0 t ≠ 0) :
    ∃ f : (V n × k) ≃ₗ[k] V (n+1), ∀ s a, f (s,a) = D.pad n s + a • t := by
  obtain ⟨e,he,_⟩ := h
  let f : (V n × k) →ₗ[k] V (n+1) :=
    (D.pad n).coprod ((LinearMap.id : k →ₗ[k] k).smulRight t)
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      rintro ⟨s,a⟩ eq
      change D.pad n s + a • t = 0 at eq
      have zero := (D.kernel n pos _).mpr ⟨s,rfl⟩
      have va := congrArg (D.val (n+1) 0) eq
      rw [map_add,zero,zero_add,map_smul,smul_eq_mul,map_zero] at va
      have ea := (mul_eq_zero.mp va).resolve_right ht
      subst a
      rw [zero_smul,add_zero] at eq
      have u : e s = e 0 := by
        apply determined ∅
        intro x _ y g
        rw [← he s x y g,← he 0 x y g,← D.regular n pos _ (Affine.Point.some_ne_zero g),
          eq,map_zero,map_zero]
      rw [e.injective u]
      rfl
    · intro v
      let a := D.val (n+1) 0 v / D.val (n+1) 0 t
      have van : D.val (n+1) 0 (v - a • t) = 0 := by
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]
      obtain ⟨s,eq⟩ := (D.kernel n pos _).mp van
      exact ⟨(s,a), (eq_sub_iff_add_eq.mp eq)⟩
  exact ⟨LinearEquiv.ofBijective f bij,fun _ _ => rfl⟩

end CoordinateSections
end
end ACSP.Inversion.HamiltonCurve.Pole
