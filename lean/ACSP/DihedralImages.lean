import ACSP.AffineDihedral

/-! # Images of the two congruence kernels in the dihedral group -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

variable {k : Type} [Field k] {H J : Subgroup C}
open DihedralGroup

omit [TopologicalSpace C] [Fact r.Prime] in
theorem common_sign (q : C →* DihedralGroup r) (sign : ∀ x, slope (q x) = κ x)
    {a b : ZMod r} (h : q '' (H : Set C) = {1,.sr a}) (j : q '' (J : Set C) = {1,.sr b})
    (common : ∃ x ∈ (H ⊓ J : Subgroup C), κ x = -1) : a = b := by
  obtain ⟨x,hx,neg⟩ := common
  have ne : q x ≠ 1 := by
    intro eq
    have t := sign x
    rw [eq,map_one,neg] at t
    exact (by decide : (1 : ℤˣ) ≠ -1) t
  have u : q x ∈ ({1,.sr a} : Set (DihedralGroup r)) := h ▸ Set.mem_image_of_mem q hx.1
  have v : q x ∈ ({1,.sr b} : Set (DihedralGroup r)) := j ▸ Set.mem_image_of_mem q hx.2
  exact DihedralGroup.sr.inj (((Set.mem_insert_iff.mp u).resolve_left ne).symm.trans
    ((Set.mem_insert_iff.mp v).resolve_left ne))

variable (r) [Fact (2 < r)] [CharP k r]

theorem Pair.images (d : Pair κ H J k) (lc : IsLocallyConstant κ) :
    ∃ (q : C →* DihedralGroup r) (a b : ZMod r), IsLocallyConstant q ∧
      Function.Surjective q ∧ (∀ x, slope (q x) = κ x) ∧ a - b = 1 ∧
      q '' (H : Set C) = {1,.sr a} ∧ q '' (J : Set C) = {1,.sr b} := by
  have : NeZero (2 : k) := by
    have lt := Fact.out (p := 2 < r)
    refine ⟨fun z => lt.not_ge (Nat.le_of_dvd (by decide) ?_)⟩
    exact (CharP.cast_eq_zero_iff k r 2).mp (by simpa using z)
  let _ : Algebra (ZMod r) k := (ZMod.castHom (dvd_refl r) k).toAlgebra
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod r) (sub_ne_zero.mpr d.ne)
  let b : cocycles κ r := ⟨φ ∘ d.a,fun x y => by
    simp only [Function.comp_apply,d.mul,map_add]
    rcases Int.units_eq_one_or (κ x) with h | h <;> simp [h,Units.smul_def],d.lc.comp φ⟩
  have image (L : Subgroup C) (w : k)
      (comm : ∀ x ∈ L, d.a x + κ x • w = w - d.a x)
      (neg : ∃ x ∈ L, κ x = -1) :
      finiteMap b '' (L : Set C) = {1,.sr (-φ w)} := by
    have e (x : C) (hx : x ∈ L) (h : κ x = -1) : finiteMap b x = .sr (-φ w) := by
      have t := comm x hx
      rw [h] at t
      change affine (κ x) (φ (d.a x)) = _
      rw [reflection_eq t,h]
      simp [affine]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rcases Int.units_eq_one_or (κ x) with h | h
      · apply Set.mem_insert_iff.mpr
        left
        have t := comm x hx
        rw [h,one_smul,add_comm,sub_eq_add_neg] at t
        have z : d.a x = 0 := by
          apply (mul_eq_zero.mp (show (2 : k) * d.a x = 0 by
            rw [two_mul,← eq_neg_iff_add_eq_zero]; exact add_left_cancel t)).resolve_left
          exact NeZero.ne _
        change affine (κ x) (φ (d.a x)) = _
        rw [h,z,map_zero]
        simp [affine]
      exact Set.mem_insert_iff.mpr (Or.inr (e x hx h))
    obtain ⟨x,hx,negx⟩ := neg
    rintro y (rfl | hy)
    · exact ⟨1,L.one_mem,map_one _⟩
    exact ⟨x,hx,(e x hx negx).trans (Set.mem_singleton_iff.mp hy).symm⟩
  have i := image H d.u d.first d.sign₀
  have j := image J d.v d.second d.sign₁
  have eq : -φ d.u - -φ d.v = 1 := by rw [neg_sub_neg,← map_sub,hφ]
  refine ⟨finiteMap b,-φ d.u,-φ d.v,finiteMap_lc b lc,?_,slope_map b,eq,i,j⟩
  obtain ⟨x,_,hx⟩ := (show DihedralGroup.sr (-φ d.u) ∈ finiteMap b '' (H : Set C) by rw [i]; simp)
  obtain ⟨y,_,hy⟩ := (show DihedralGroup.sr (-φ d.v) ∈ finiteMap b '' (J : Set C) by rw [j]; simp)
  exact onto_reflections _ x y _ _ hx hy eq

end
end ACSP.Arithmetic.Dihedral
