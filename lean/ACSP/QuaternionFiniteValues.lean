import ACSP.AlbertReflectionGeneration

/-! # Linear forms with finite image on the quaternionic norm-one group -/
namespace ACSP.Hermitian.QuaternionModel
open Filter Topology QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {K D : Type} [NontriviallyNormedField K] [CharZero K] [Ring D] [StarRing D]
    [Algebra K D] (B : QuaternionModel K D)

theorem circle_finite {s : Set K} (fin : s.Finite) {a b c : K} (na : a ≠ 0)
    (values : ∀ t : K, 1 - a*t^2 ≠ 0 →
      ∃ r ∈ s, (1 + a*t^2)*b + 2*t*c = (1 - a*t^2)*r) : b = 0 ∧ c = 0 := by
  have near : ∀ᶠ t : K in 𝓝 0, (1 + a*t^2)*b + 2*t*c = (1 - a*t^2)*b := by
    have good : ∀ᶠ t : K in 𝓝 0, ∀ r ∈ s, r ≠ b →
        (1 + a*t^2)*b + 2*t*c - (1 - a*t^2)*r ≠ 0 := by
      apply (eventually_all_finite fin).mpr
      intro r hr
      by_cases eq : r = b
      · exact Eventually.of_forall fun t h => (h eq).elim
      have ct : Continuous (fun t : K => (1 + a*t^2)*b + 2*t*c - (1 - a*t^2)*r) := by fun_prop
      exact ((ct.continuousAt (x := 0)).eventually_ne
        (show (1 + a*0^2)*b + 2*0*c - (1 - a*0^2)*r ≠ 0 by simp [sub_ne_zero.mpr (Ne.symm eq)])).mono
          fun _ h _ => h
    have ct : Continuous (fun t : K => 1 - a*t^2) := by fun_prop
    filter_upwards [good,(ct.continuousAt (x := 0)).eventually_ne (by simp : 1 - a*0^2 ≠ 0)] with t h n
    obtain ⟨r,hr,eq⟩ := values t n
    have e : r = b := Classical.byContradiction fun ne => h r hr ne (sub_eq_zero.mpr eq)
    rwa [e] at eq
  have neg : Tendsto (fun t : K => -t) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:K)
  have nz : ∀ᶠ t : K in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,nt,h,k⟩ := (nz.and ((near.and (neg.eventually near)).filter_mono nhdsWithin_le_nhds)).exists
  change (1+a*(-t)^2)*b + 2*(-t)*c = (1-a*(-t)^2)*b at k
  constructor
  · apply (mul_eq_zero.mp (show (a*t^2)*b = 0 by linear_combination (h+k)/4)).resolve_left
    exact mul_ne_zero na (pow_ne_zero _ nt)
  exact (mul_eq_zero.mp (show t*c = 0 by linear_combination (h-k)/4)).resolve_left nt

variable {a b : K}
local notation "Q" => ℍ[K,a,b]

theorem unit_circle_zero (f : Q →ₗ[K] K) {s : Set K} (fin : s.Finite)
    (values : ∀ u, star u * u = 1 → f u ∈ s)
    (y : Q) (py : star y = -y) {c : K} (nc : c ≠ 0) (sq : y*y = c • (1:Q)) :
    f 1 = 0 ∧ f y = 0 := by
  apply circle_finite fin nc
  intro t nt
  let r := 1 + c*t^2
  let m := 2*t
  let z := 1 - c*t^2
  let w := r • (1:Q) + m • y
  have h : star w * w = z^2 • (1:Q) := by
    simp only [w,star_add,QuaternionAlgebra.star_smul,star_one,py,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,neg_mul,sq,mul_one,one_mul]
    unfold r m z
    module
  have u : star (z⁻¹ • w) * (z⁻¹ • w) = 1 := by
    rw [QuaternionAlgebra.star_smul,smul_mul_assoc,mul_smul_comm,h,smul_smul,smul_smul,
      ← pow_two,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nt),one_smul]
  refine ⟨_,values _ u,?_⟩
  change _ = z * f (z⁻¹ • w)
  rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ (show z ≠ 0 from nt)]
  simp only [w,map_add,map_smul,smul_eq_mul]
  rfl

theorem finite_on_unit_quaternions (ha : a ≠ 0) (hb : b ≠ 0) (f : Q →ₗ[K] K)
    {s : Set K} (fin : s.Finite) (values : ∀ u, star u * u = 1 → f u ∈ s) :
    ∀ x, f x = 0 := by
  let i : Q := ⟨0,1,0,0⟩
  let j : Q := ⟨0,0,1,0⟩
  let k : Q := ⟨0,0,0,1⟩
  obtain ⟨o,hi⟩ := unit_circle_zero f fin values i (by ext <;> simp [i]) ha
    (by ext <;> simp [i])
  have hj := (unit_circle_zero f fin values j (by ext <;> simp [j]) hb
    (by ext <;> simp [j])).2
  have hk := (unit_circle_zero f fin values k (by ext <;> simp [k]) (neg_ne_zero.mpr (mul_ne_zero ha hb))
    (by ext <;> simp [k])).2
  intro x
  rw [show x = x.re • (1:Q) + x.imI • i + x.imJ • j + x.imK • k by ext <;> simp [i,j,k]]
  simp [o,hi,hj,hk]

end
end ACSP.Hermitian.QuaternionModel

