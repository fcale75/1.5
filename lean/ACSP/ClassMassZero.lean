import ACSP.ClassMassLevel

/-! # The subspace of functions of zero mass at all sufficiently small levels -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

structure ClassData (Γ : Subgroup A) where
  sq : SquareFactors Γ
  fin : ∀ U : OpenSubgroup A, Finite (Classes Γ U.toSubgroup)
  base : OpenSubgroup A
  compact : IsCompact (base : Set A)

omit [CharZero K] [IsTopologicalGroup A] in
theorem open_fixed {σ : A →* X ≃ₗ[K] X} {x : X}
    (lc : IsLocallyConstant (fun g => σ g x)) :
    ∃ U : OpenSubgroup A, ∀ u ∈ U, σ u x = x := by
  let H : Subgroup A := {
    carrier := {g | σ g x = x}
    one_mem' := by change σ 1 x = x; rw [map_one]; rfl
    mul_mem' := by
      intro a b ha hb
      change σ (a*b) x = x
      rw [map_mul,LinearEquiv.mul_apply,show σ b x = x from hb]
      exact ha
    inv_mem' := by
      intro a ha
      change σ a⁻¹ x = x
      rw [map_inv]
      exact (σ a).symm_apply_eq.mpr (Eq.symm ha) }
  exact ⟨⟨H,lc.isOpen_fiber x⟩,fun _ h => h⟩

namespace ClassData
variable (D : ClassData Γ)

def total (U : OpenSubgroup A) : (A → K) →ₗ[K] K :=
  let _ := D.fin U
  levelMass Γ U

def nullSpace (K : Type) [Field K] [CharZero K] : Submodule K (A → K) where
  carrier := {f | ∀ᶠ U : OpenSubgroup A in atBot, D.total U f = 0}
  zero_mem' := Eventually.of_forall fun U => map_zero _
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg] with U h k
    rw [map_add,h,k,zero_add]
  smul_mem' := by
    intro a f hf
    filter_upwards [hf] with U h
    rw [map_smul,h,smul_zero]

theorem constant_nonzero : (1 : A → K) ∉ D.nullSpace K := by
  intro h
  obtain ⟨U,e,le⟩ := (Filter.Eventually.and
    (show ∀ᶠ U : OpenSubgroup A in atBot, D.total U (1 : A → K) = 0 from h)
    (eventually_le_atBot D.base)).exists
  have := D.fin U
  exact levelMass_one (Γ := Γ) (K := K) U (D.compact.of_isClosed_subset U.isClosed le) e

theorem translate_sub (g : A) (f : A → K)
    (left : ∀ γ ∈ Γ, ∀ a, f (γ*a) = f a)
    (lc : IsLocallyConstant (fun a => R a f)) : R g f - f ∈ D.nullSpace K := by
  have lcg : IsLocallyConstant (fun a => R a (R g f)) := by
    simp_rw [← LinearEquiv.mul_apply,← map_mul]
    exact lc.comp_continuous (continuous_id.mul continuous_const)
  obtain ⟨V,hV⟩ := open_fixed (σ := R) lc
  obtain ⟨W,hW⟩ := open_fixed (σ := R) lcg
  filter_upwards [eventually_le_atBot D.base,eventually_le_atBot V,eventually_le_atBot W]
    with U le v w
  have := D.fin U
  rw [map_sub,sub_eq_zero]
  exact levelMass_translate U (D.compact.of_isClosed_subset U.isClosed le) D.sq g f left
    (fun u hu => hV _ (v hu)) (fun u hu => hW _ (w hu))

end ClassData

end
end ACSP.ClassSet

