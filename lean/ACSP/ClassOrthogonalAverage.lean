import ACSP.ClassOrthogonal

/-! # Testing orthogonality on the fixed subspace of the kernel -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

variable (M : Occurrence Γ π)
local notation "τ" => Shear.restrict (regular A K) M.M M.stable

namespace Occurrence
variable (D : ClassData Γ) (e : K ≃+* ℂ)
local notation "pair" => D.innerValue e

theorem pair_translate (g : A) (x y : M.M) :
    M.against D e (τ g y) (τ g x) = M.against D e y x :=
  D.innerValue_translate e g
    (show x.val ∈ ClassData.forms Γ K from ⟨M.left _ x.property,M.smooth _ x.property⟩)
    (show y.val ∈ ClassData.forms Γ K from ⟨M.left _ y.property,M.smooth _ y.property⟩)

def orthogonal : Submodule K M.M :=
  ⨅ y : M.p.ker, (M.against D e y.val).ker

theorem mem_orthogonal (x : M.M) :
    x ∈ M.orthogonal D e ↔ ∀ y ∈ M.p.ker, M.against D e y x = 0 := by
  rw [orthogonal,Submodule.mem_iInf]
  exact ⟨fun h y hy => h ⟨y,hy⟩,fun h y => h _ y.property⟩

omit [IsTopologicalGroup A] [CharZero K] in
theorem kernel_action (g : A) {y : M.M} (hy : y ∈ M.p.ker) : τ g y ∈ M.p.ker := by
  change M.p (τ g y) = 0
  exact (M.intertwine g y).symm.trans (by rw [LinearMap.mem_ker.mp hy,map_zero])

theorem orthogonal_stable : Stable (τ) (M.orthogonal D e) := by
  intro g x hx
  rw [M.mem_orthogonal] at hx ⊢
  intro y hy
  have h := M.pair_translate D e g x (τ g⁻¹ y)
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
  exact h.trans (hx _ (M.kernel_action g⁻¹ hy))

theorem orthogonal_of_fixed (U : Subgroup A) (cp : IsCompact (U : Set A)) (x : M.M)
    (fix : x ∈ fixedSpace (τ) U)
    (test : ∀ y ∈ M.p.ker ⊓ fixedSpace (τ) U, M.against D e y x = 0) :
    x ∈ M.orthogonal D e := by
  classical
  rw [M.mem_orthogonal]
  intro y hy
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp cp
  have lc : IsLocallyConstant (fun g : U => τ g.val y) :=
    (M.smooth_source y).comp_continuous continuous_subtype_val
  let S := lc.range_finite.toFinset
  have mem (b) : b ∈ S ↔ ∃ g : U, τ g.val y = b := lc.range_finite.mem_toFinset
  have nz : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨_,(mem _).mpr ⟨1,rfl⟩⟩).ne'
  have ker : ∑ b ∈ S, b ∈ M.p.ker := by
    apply Submodule.sum_mem
    intro b hb
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    exact M.kernel_action u.val hy
  have fixed : ∑ b ∈ S, b ∈ fixedSpace (τ) U := by
    intro g hg
    rw [map_sum]
    refine Finset.sum_bij (fun b _ => τ g b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      obtain ⟨u,rfl⟩ := (mem b).mp hb
      exact (mem _).mpr ⟨⟨g*u.val,U.mul_mem hg u.property⟩,by rw [map_mul,LinearEquiv.mul_apply]⟩
    · exact fun _ _ _ _ h => (τ g).injective h
    intro b hb
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    let v : U := ⟨g⁻¹*u.val,U.mul_mem (U.inv_mem hg) u.property⟩
    refine ⟨_,(mem _).mpr ⟨v,rfl⟩,?_⟩
    rw [← LinearEquiv.mul_apply,← map_mul,show g*v.val = u.val from mul_inv_cancel_left _ _]
  let W := M.rightKernel D e x
  have sub : ∑ b ∈ S, (b-y) ∈ W := by
    apply Submodule.sum_mem
    intro b hb
    obtain ⟨u,rfl⟩ := (mem b).mp hb
    have h := M.pair_translate D e u.val x y
    rw [fix _ u.property] at h
    change pair x.val ((τ u.val y).val - y.val) = 0
    rw [sub_eq_add_neg,D.innerValue_add_right]
    change M.against D e _ x + pair x.val (-y.val) = 0
    rw [h]
    change pair x.val y.val + pair x.val (-y.val) = 0
    rw [← D.innerValue_add_right,add_neg_cancel]
    exact W.zero_mem
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul K] at sub
  have s : ∑ b ∈ S, b ∈ W := test _ ⟨ker,fixed⟩
  have result := W.sub_mem s sub
  rw [sub_sub_cancel] at result
  exact (W.smul_mem_iff nz).mp result

end Occurrence

end
end ACSP.ClassSet

