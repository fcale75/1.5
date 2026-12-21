import ACSP.PrescribedNegativeValue
import ACSP.QuaternaryEverywhere

/-! # Classification in the signatures of the two theorems

The original coordinates are arbitrary. To recover the real signatures
from the rational normal form, extend the rational change of coordinates
separately at each real embedding. -/
namespace ACSP.Arithmetic.RealIsometries
open Hermitian Hermitian.QuaternionModel Module QuadraticForms
noncomputable section

variable {F D W V : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [AddCommGroup W] [Module D W] [AddCommGroup V] [Module D V]
    {B : QuaternionModel F D} {H : Form D W} {K : Form D V} {σ : F →+* ℝ}
    {m : ℕ} {a : Fˣ}
variable (b : W ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D))

set_option maxHeartbeats 800000
set_option Elab.async false
omit [NumberField F] in
theorem real_of_normal (sign : singleNegative σ a) (f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] W)
    (eq : ∀ x y, H.h (f x) (f y) = (B.hermitian (oneNegative a m)).h x y) :
    RealSignature B b H σ := by
  intro τ
  let u : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D) := b.symm.trans f.symm
  let R := extendEquiv (B.toLocal τ) u
  let d := oneNegative a m
  have eval (x : W) : realCoordinates B τ b R x = B.toLocal τ ∘ f.symm x := by
    change extendLinear (B.toLocal τ) u.toLinearMap (B.toLocal τ ∘ b x) = _
    rw [extend_point]
    simp [u]
  have good (j : (Fin 3 ⊕ Fin m)) (ne : j ≠ .inl 0) : 0 < (localDiagonal d τ j).val := by
    change 0 < τ (oneNegative a m j).val
    rw [positive_entries _ _ _ ne,Units.val_one,map_one]
    exact zero_lt_one
  refine ⟨R,localDiagonal d τ,?_,?_,?_⟩
  · intro x y
    rw [eval,eval,local_form,← eq,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · rintro rfl
    exact ⟨.inl 0,sign.1,good⟩
  intro ne j
  by_cases h : j = .inl 0
  · subst j
    exact sign.2 τ ne
  exact good j h

variable {b}

theorem RealSignature.iff_normal (hd : B.definite) (sign : singleNegative σ a) :
    RealSignature B b H σ ↔ ∃ f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] W,
      ∀ x y, H.h (f x) (f y) = (B.hermitian (oneNegative a m)).h x y := by
  let _ : FiniteDimensional D W := Module.Finite.of_surjective b.symm.toLinearMap b.symm.surjective
  have dim : 3 + m = finrank D W := by rw [b.finrank_eq,finrank_pi_fintype]; simp
  exact ⟨fun h => h.normal hd ((reduced_norm F).model hd σ) sign dim,
    fun ⟨f,eq⟩ => real_of_normal b sign f eq⟩

theorem RealSignature.isometric {c : V ≃ₗ[D] ((Fin 3 ⊕ Fin m) → D)} (hd : B.definite)
    (s : RealSignature B b H σ) (t : RealSignature B c K σ) :
    ∃ u : W ≃ₗ[D] V, ∀ x y, K.h (u x) (u y) = H.h x y := by
  obtain ⟨a,sign⟩ := singleNegative_exists σ
  obtain ⟨f,hf⟩ := (RealSignature.iff_normal hd sign).mp s
  obtain ⟨g,hg⟩ := (RealSignature.iff_normal hd sign).mp t
  refine ⟨f.symm.trans g,fun x y => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hg,← hf,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end
end ACSP.Arithmetic.RealIsometries
