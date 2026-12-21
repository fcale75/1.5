import ACSP.LocalNorm

/-!
# From weak approximation on the norm-one group to length correction

If c is any global correction and x is a local one, then x c⁻¹
has norm one. Approximate that element by a rational norm-one element
d and use d c. The neighborhood of c need not be uniform in c.
-/
namespace ACSP.Hermitian
open Filter Topology

variable {D A : Type*} [DivisionRing D] [StarRing D] [Ring A] [StarRing A]
    [TopologicalSpace A] {f : D →+* A}

def WeakNormOne (f : D →+* A) : Prop :=
  ∀ u : A, u * star u = 1 → ∀ W ∈ 𝓝 u, ∃ d : D, d * star d = 1 ∧ f d ∈ W

theorem normalized {a c : D} (h : c * a * star c = 1) : c⁻¹ * star c⁻¹ = a := by
  have nc : c ≠ 0 := by rintro rfl; simp at h
  rw [star_inv₀,← mul_one c⁻¹,← h,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ nc,one_mul,mul_inv_cancel_right₀ (star_ne_zero.mpr nc)]

theorem norm_approximation [TopologicalSpace D] [ContinuousMul A] (emb : IsInducing f)
    (st : ∀ x, f (star x) = star (f x)) (loc : LocalNorm A) (weak : WeakNormOne f) :
    NormApproximation D := by
  intro B hB
  rw [emb.nhds_eq_comap,map_one,mem_comap] at hB
  obtain ⟨W,hW,sub⟩ := hB
  have ct := emb.continuous.tendsto 1
  rw [map_one] at ct
  filter_upwards [ct.eventually (loc (interior W) (interior_mem_nhds.mpr hW))] with a lift ha
  obtain ⟨c,hc⟩ := ha
  have nc : c ≠ 0 := by rintro rfl; simp at hc
  have sa : star a = a := by
    rw [← normalized hc,star_mul,star_star]
  obtain ⟨x,hx,good⟩ := lift (by rw [← st,sa])
  let u := x * f c⁻¹
  have nu : u * star u = 1 := by
    unfold u
    rw [star_mul,← st,← mul_assoc,mul_assoc x,← map_mul,normalized hc,good]
  have eq : u * f c = x := by
    unfold u
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ nc,map_one,mul_one]
  have tend : Tendsto (fun y => y * f c) (𝓝 u) (𝓝 (u * f c)) :=
    (continuous_id.mul continuous_const).tendsto u
  rw [eq] at tend
  obtain ⟨d,hd,hdW⟩ := weak u nu _ (tend (mem_interior_iff_mem_nhds.mp hx))
  refine ⟨d*c,sub ?_,?_⟩
  · rw [Set.mem_preimage,map_mul]
    exact hdW
  rw [star_mul,← mul_assoc,mul_assoc d,mul_assoc d,hc,mul_one,hd]

end ACSP.Hermitian
