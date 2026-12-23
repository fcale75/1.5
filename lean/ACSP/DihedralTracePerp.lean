import ACSP.DihedralTraceAxis

/-! # Positivity perpendicular to the rational negative line -/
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

include sig in
theorem away_length {y : V} {c : F} (orth : H.h y u = 0) (yy : H.h y y = e₀ c) :
    0 ≤ T c ∧ (T c = 0 → y = 0) := by
  by_cases h : y = 0
  · subst y
    rw [zero_left] at yy
    have t := (e₀).injective (yy.symm.trans (map_zero _).symm)
    simp [t]
  have k : 0 < T c := by
    apply positive
    intro τ
    by_cases e : τ = σ
    · subst τ
      exact sig.2.2.1 y h orth c yy
    exact sig.2.2.2 τ e y h c yy
  exact ⟨k.le,fun t => (k.ne' t).elim⟩

include sig in
theorem traced_perp (defi : R.definite) (neg : T a < 0)
    (x : V) (nx : x ≠ 0) (perp : (H₀).h x u = 0)
    (r : ℚ) (len : (H₀).h x x = d₀ r) : 0 < r := by
  obtain ⟨y,q,eq,orth,cross⟩ := decompose_axis sig x
  obtain ⟨c,yy⟩ := B.fixed (H.symm y y).symm
  have t := axis_length B sig orth yy.symm q
  rw [← eq] at t
  have e := (d₀).injective (len.symm.trans (traced_length M H compat t))
  change transfer R B (H.h x u) = 0 at perp
  rw [cross] at perp
  obtain ⟨hc,zc⟩ := away_length sig orth yy.symm
  obtain ⟨hq,zq⟩ := norm_complement M sig.other neg defi q perp
  rw [e,map_add]
  by_contra! hn
  have yz := zc (by linarith only [hc,hq,hn])
  have qz := zq (by linarith only [hc,hq,hn])
  exact nx (by rw [eq,yz,qz,zero_smul,add_zero])

end
end ACSP.Hermitian.Trace
