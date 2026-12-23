import ACSP.DihedralTraceSigns

/-! # A scalar multiple with negative trace at a prescribed real place -/
namespace ACSP.Hermitian.Trace
open NumberField Module Inversion.Index
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "T" => Algebra.trace ℚ F
local notation "b₀" => Module.finBasis ℚ F
open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] (b : Basis I ℚ F)

theorem dense_real : DenseRange (fun x : F => fun i => real b i x) := by
  let f : I → ℚ → ℝ := fun _ q => (q : ℝ)
  have dense : DenseRange (Pi.map f) :=
    DenseRange.piMap (f := f) (fun _ => Rat.denseRange_cast)
  have ct : Continuous (fun z : I → ℝ => coordinates b *ᵥ z) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  apply ((mulVec_surjective_iff_isUnit.mpr (coordinates_unit b)).denseRange.comp dense ct).mono
  rintro _ ⟨q,rfl⟩
  refine ⟨∑ j, b j * (q j : F),?_⟩
  funext i
  simp only [map_sum,map_mul,map_ratCast]
  rfl

theorem negative_multiple {σ : F →+* ℝ} {a : F} (neg : σ a < 0) :
    ∃ c : F, c ≠ 0 ∧ T (a*c^2) < 0 := by
  let w := b₀
  obtain ⟨i,hi⟩ := (real_bijective w).2 σ
  let q := fun z : Fin (finrank ℚ F) → ℝ => ∑ j, real w j a * z j ^ 2
  have ct : Continuous q := continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).pow 2)
  have h : q (Pi.single i 1) < 0 := by
    simp [q,Pi.single_apply,ite_pow,mul_ite,hi,neg]
  obtain ⟨c,hc⟩ := (dense_real w).exists_mem_open (isOpen_lt ct continuous_const)
    ⟨Pi.single i 1,h⟩
  have t : (T (a*c^2) : ℝ) < 0 := by
    rw [trace_sum w]
    simp only [map_mul,map_pow]
    exact hc
  refine ⟨c,?_,by exact_mod_cast t⟩
  rintro rfl
  simp at t

end
end ACSP.Hermitian.Trace
