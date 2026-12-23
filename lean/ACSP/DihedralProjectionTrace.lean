import ACSP.DihedralProjectionSign

/-! # The projected direction after restriction of scalars

The sign is strict at the distinguished place, or the length vanishes
in the number field. Only the strict case needs approximation.
-/
namespace ACSP.Hermitian.Trace
open NumberField Module QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {F D E : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra ℚ D] [DivisionRing E] [StarRing E] [Algebra F E]
    (R : QuaternionModel ℚ D) (B : QuaternionModel F E)
local notation "T" => Algebra.trace ℚ F
local notation "ι" => algebraMap ℚ F
local notation "d₀" => algebraMap ℚ D
local notation "e₀" => algebraMap F E
variable {R B} (M : BaseChange R B)
variable {V : Type} [AddCommGroup V] [Module E V] {H : Form E V}
    [Module D V] (compat : ∀ (x : D) (y : V), x • y = embed M x • y)
open QuaternionModel Isotropic
variable [IsTotallyReal F] {σ : F →+* ℝ} {u : V} {a : F}
    (sig : Signature H σ u a)
local notation "H₀" => traced M H compat
variable {L₀ L₁ : Submodule E V} (left : PositiveOn H σ L₀)
    (right : PositiveOn H σ L₁) (sep : Separated H σ L₀ L₁)
local notation "L₀'" => restrictSpace M compat L₀
local notation "L₁'" => restrictSpace M compat L₁

theorem nonpositive_multiple {d : F} (le : σ d ≤ 0) :
    ∃ c : F, c ≠ 0 ∧ T (d*c^2) ≤ 0 := by
  rcases le.eq_or_lt with e|neg
  · have z : d = 0 := σ.injective (e.trans (map_zero σ).symm)
    exact ⟨1,one_ne_zero,by simp [z]⟩
  obtain ⟨c,h,t⟩ := negative_multiple neg
  exact ⟨c,h,t.le⟩

include sig left right sep in
theorem trace_projection [FiniteDimensional E V] :
    (H₀).ProjectionWitness (L₀') (L₁') := by
  obtain ⟨x,hx,y,hy,ne,p,d,dd,le⟩ := projected_nonpositive B sig right sep
  obtain ⟨c,hc,t⟩ := nonpositive_multiple le
  let r := e₀ c
  have rn : r ≠ 0 := (map_ne_zero _).mpr hc
  have nx : x ≠ 0 := by
    intro z
    have q := p _ hy
    rw [H.sub_left,z,zero_left,zero_sub,neg_eq_zero] at q
    exact ne (z.trans (right.anisotropic _ hy q).symm)
  have n := smul_ne_zero rn nx
  obtain ⟨b,hb⟩ := B.fixed (H.symm (r • x) (r • x)).symm
  have bp : 0 < T b := by
    apply positive
    intro τ
    by_cases e : τ = σ
    · subst τ
      exact left _ (L₀.smul_mem _ hx) n b hb.symm
    exact sig.2.2.2 τ e _ n b hb.symm
  refine ⟨r • x,L₀.smul_mem _ hx,r • y,L₁.smul_mem _ hy,
    fun eq => ne (smul_right_injective V rn eq),?_,T b,T (d*c^2),
    traced_length M H compat hb.symm,bp,?_,t⟩
  · change transfer R B (H.h _ _) = 0
    rw [← smul_sub,H.mul,p _ (L₁.smul_mem _ hy),mul_zero,map_zero]
  apply traced_length
  rw [← smul_sub,H.mul,H.mul_right,dd]
  unfold r
  rw [B.star_scalar,← map_mul,← map_mul]
  congr 1
  ring

end
end ACSP.Hermitian.Trace
