import ACSP.DihedralProduct

/-! # Two reflections with distinct fixed points

The two subgroups commute in the affine action with the respective
reflections. A sign-reversing element in each therefore acts by the
specified reflection. Their product gives the first translation.
-/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

variable {k : Type} [Field k] {H J : Subgroup C}

structure Pair (κ : C →* ℤˣ) (H J : Subgroup C) (k : Type) [Field k] where
  a : C → k
  lc : IsLocallyConstant a
  mul : ∀ x y, a (x*y) = a x + κ x • a y
  u : k
  v : k
  ne : v ≠ u
  first : ∀ x ∈ H, a x + κ x • u = u - a x
  second : ∀ x ∈ J, a x + κ x • v = v - a x
  sign₀ : ∃ x ∈ H, κ x = -1
  sign₁ : ∃ x ∈ J, κ x = -1

theorem reflection_eq [NeZero (2 : k)] {x u : k}
    (h : x + (-1 : ℤˣ) • u = u - x) : x = u := by
  have e : x - u = u - x := by simpa [Units.smul_def,sub_eq_add_neg] using h
  have z : (2 : k) * (x - u) = 0 := by
    rw [two_mul]
    exact (eq_neg_iff_add_eq_zero.mp (by rw [neg_sub]; exact e))
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (NeZero.ne _))

variable (r) [Fact (2 < r)] [CharP k r]

theorem Pair.translation (d : Pair κ H J k) :
    ∃ (s : C) (_ : κ s = -1) (b : cocycles κ r) (n : κ.ker),
      b.val n.val = 1 := by
  have : NeZero (2 : k) := by
    have lt := Fact.out (p := 2 < r)
    refine ⟨fun z => lt.not_ge (Nat.le_of_dvd (by decide) ?_)⟩
    exact (CharP.cast_eq_zero_iff k r 2).mp (by simpa using z)
  obtain ⟨s,hs,neg⟩ := d.sign₀
  obtain ⟨t,ht,neg'⟩ := d.sign₁
  have f := d.first s hs
  have g := d.second t ht
  rw [neg] at f
  rw [neg'] at g
  let n : κ.ker := ⟨t*s,MonoidHom.mem_ker.mpr (by rw [map_mul,neg,neg',neg_mul_neg,one_mul])⟩
  have e : d.a n.val = d.v - d.u := by
    change d.a (t*s) = _
    rw [d.mul,reflection_eq f,reflection_eq g,neg']
    simp [Units.smul_def,sub_eq_add_neg]
  let _ : Algebra (ZMod r) k := (ZMod.castHom (dvd_refl r) k).toAlgebra
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod r) (sub_ne_zero.mpr d.ne)
  refine ⟨s,neg,⟨φ ∘ d.a,?_,d.lc.comp φ⟩,n,?_⟩
  · intro x y
    simp only [Function.comp_apply,d.mul,map_add]
    rcases Int.units_eq_one_or (κ x) with h | h <;> simp [h,Units.smul_def]
  exact (congrArg φ e).trans hφ

end
end ACSP.Arithmetic.Dihedral
