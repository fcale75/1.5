import ACSP.ClassMassConstant

/-! # The normalized functional on smooth automorphic functions -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

namespace ClassData
variable (D : ClassData Γ)

theorem functional_exists (K : Type) [Field K] [CharZero K] :
    ∃ l : (A → K) →ₗ[K] K, l 1 = 1 ∧ ∀ f ∈ D.nullSpace K, l f = 0 := by
  let p := (D.nullSpace K).mkQ
  have ne : p 1 ≠ 0 := fun h => D.constant_nonzero ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K ne
  refine ⟨l.comp p,hl,fun f h => ?_⟩
  have e : p f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [LinearMap.comp_apply,e,map_zero]

def mean (K : Type) [Field K] [CharZero K] : (A → K) →ₗ[K] K :=
  (D.functional_exists K).choose

theorem mean_translate (g : A) {f : A → K} (h : f ∈ forms Γ K) :
    D.mean K (R g f) = D.mean K f := by
  rw [← sub_eq_zero,← map_sub]
  exact (D.functional_exists K).choose_spec.2 _ (D.translate_sub g f h.1 h.2)

theorem mean_zero {f : A → K} (hf : f ∈ forms Γ K) (h : D.mean K f = 0) :
    f ∈ D.nullSpace K := by
  obtain ⟨c,hc⟩ := D.modulo_constant ⟨f,hf⟩
  have e : D.mean K (f - c • 1) = 0 := (D.functional_exists K).choose_spec.2 _ hc
  have one : D.mean K 1 = 1 := (D.functional_exists K).choose_spec.1
  rw [map_sub,h,map_smul,one,smul_eq_mul,mul_one,zero_sub,neg_eq_zero] at e
  change f - c • 1 ∈ _ at hc
  rwa [e,zero_smul,sub_zero] at hc

end ClassData

end
end ACSP.ClassSet

