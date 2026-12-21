import ACSP.ClassMassZero

/-! # Every smooth automorphic function is constant modulo functions of mass zero -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

namespace ClassData
variable (D : ClassData Γ)

def forms (Γ : Subgroup A) (K : Type) [Field K] : Submodule K (A → K) where
  carrier := {f | (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ IsLocallyConstant (fun g => regular A K g f)}
  zero_mem' := ⟨fun _ _ _ => rfl,by simp only [map_zero]; exact IsLocallyConstant.const _⟩
  add_mem' := by
    rintro f g ⟨l,m⟩ ⟨l',m'⟩
    refine ⟨fun γ h a => by simp only [Pi.add_apply,l γ h,l' γ h],?_⟩
    simp only [map_add]
    exact m.add m'
  smul_mem' := by
    rintro c f ⟨l,m⟩
    refine ⟨fun γ h a => by simp only [Pi.smul_apply,l γ h],?_⟩
    simp only [map_smul]
    exact m.comp (c • ·)

omit [CharZero K] in
theorem forms_stable : Stable (R) (forms Γ K) := by
  rintro g x ⟨l,m⟩
  refine ⟨fun γ h a => ?_,?_⟩
  · change x (γ*a*g) = x (a*g)
    rw [mul_assoc,l _ h]
  simp_rw [← LinearEquiv.mul_apply,← map_mul]
  exact m.comp_continuous (continuous_id.mul continuous_const)

local notation "F₀" => forms Γ K
local notation "μ" => Shear.restrict (regular A K) (forms Γ K) forms_stable

def source (Γ : Subgroup A) (K : Type) [Field K] : Occurrence Γ
    (Shear.restrict (regular A K) (forms Γ K) forms_stable) where
  M := forms Γ K
  stable := forms_stable
  left _ h := h.1
  smooth _ h := h.2
  p := LinearMap.id
  onto := Function.surjective_id
  intertwine _ _ := rfl

theorem modulo_constant (x : F₀) : ∃ c : K, x.val - c • (1 : A → K) ∈ D.nullSpace K := by
  let M := source Γ K
  obtain ⟨W,hW⟩ := open_fixed (σ := μ) (M.smooth_source x)
  let U := D.base ⊓ W
  have fin := D.fin U
  have cp : IsCompact (U : Set A) := D.compact.inter_right W.isClosed
  obtain ⟨T⟩ := transitions (Γ := Γ) (U := U.toSubgroup) U.isOpen cp le_top
  have := M.fixed_source U.toSubgroup
  let y : fixedSpace (Shear.restrict (regular A K) M.M M.stable) U.toSubgroup := ⟨x,fun u hu => hW u hu.2⟩
  obtain ⟨z,hz⟩ := adjust_by_range (M.difference T) (M.difference_square T) y
  let w := y - M.difference T z
  have ew : w.val.val = w.val.val 1 • (1 : A → K) := by
    funext a
    have e := M.kernel_fixed T w hz 1 ⟨a,Subgroup.mem_top _⟩
    simpa only [one_mul,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using e
  refine ⟨w.val.val 1,?_⟩
  rw [← ew]
  change x.val - (x.val - (M.diffMap T z).val) ∈ _
  rw [sub_sub_cancel,M.diff_apply,Submodule.coe_sum]
  apply Submodule.sum_mem
  exact fun i _ => D.translate_sub _ z.val.val (M.left _ z.val.property) (M.smooth _ z.val.property)

end ClassData

end
end ACSP.ClassSet

