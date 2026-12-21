import ACSP.QuaternionFiniteValues

/-! # A nonzero quaternion generates the entire bimodule, even in the split case -/
namespace ACSP.Hermitian.QuaternionModel
open Filter Topology QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {K D : Type} [NontriviallyNormedField K] [CharZero K] [Ring D] [StarRing D]
    [Algebra K D] (B : QuaternionModel K D)
variable {a b : K}
local notation "Q" => ℍ[K,a,b]

omit [CharZero K] in
theorem detects_real (ha : a ≠ 0) (hb : b ≠ 0) (x : Q)
    (van : ∀ u : Q, (u*x).re = 0) : x = 0 := by
  obtain ⟨r,s,t,w⟩ := x
  have hr : r = 0 := by simpa using van 1
  have hs : s = 0 := by simpa [mk_mul_mk,ha] using van ⟨0,1,0,0⟩
  have ht : t = 0 := by simpa [mk_mul_mk,hb] using van ⟨0,0,1,0⟩
  have hw : w = 0 := by simpa [mk_mul_mk,ha,hb] using van ⟨0,0,0,1⟩
  rw [hr,hs,ht,hw]
  rfl

set_option maxHeartbeats 600000 in
theorem sandwich_zero (ha : a ≠ 0) (hb : b ≠ 0) (x : Q) (nx : x ≠ 0)
    (f : Q →ₗ[K] K) (kill : ∀ u v : Q, f (u*x*v) = 0) (y : Q) : f y = 0 := by
  obtain ⟨u,hu⟩ : ∃ u, (u*x).re ≠ 0 := by
    by_contra! h
    exact nx (detects_real ha hb x h)
  let z := u*x
  let i : Q := ⟨0,1,0,0⟩
  let j : Q := ⟨0,0,1,0⟩
  let k : Q := ⟨0,0,0,1⟩
  have id : (4*a*b*z.re) • (1:Q) =
      (a*b) • z + b • (i*z*i) + a • (j*z*j) - k*z*k := by
    ext <;> simp [i,j,k] <;> ring
  have zero (l r : Q) : f (y*(l*z*r)) = 0 := by
    simpa only [z,mul_assoc] using kill (y*l*u) r
  have eq := congrArg (fun w => f (y*w)) id
  have yz : f (y*z) = 0 := by simpa using zero 1 1
  simp only [mul_smul_comm,mul_one,mul_sub,mul_add,map_sub,map_add,map_smul,smul_eq_mul,
    yz,zero,mul_zero,add_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) hu)

theorem finite_sandwich (ha : a ≠ 0) (hb : b ≠ 0) (x : Q) (nx : x ≠ 0)
    (f : Q →ₗ[K] K) {s : Set K} (fin : s.Finite)
    (vals : ∀ u v : Q, star u * u = 1 → star v * v = 1 → f (u*x*v) ∈ s) :
    ∀ y, f y = 0 := by
  apply sandwich_zero ha hb x nx f
  have kill (v : Q) (hv : star v * v = 1) (u : Q) : f (u*x*v) = 0 := by
    let g := f.comp ((LinearMap.mulRight K v).comp (LinearMap.mulRight K x))
    exact finite_on_unit_quaternions ha hb g fin (fun r hr => vals r v hr hv) u
  intro u v
  let g := f.comp (LinearMap.mulLeft K (u*x))
  exact finite_on_unit_quaternions ha hb g (Set.finite_singleton 0) (fun r hr => kill r hr u) v

end
end ACSP.Hermitian.QuaternionModel

