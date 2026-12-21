import ACSP.BoundedUnits

/-! # A cutoff meeting every unit orbit -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

local notation "d" => Module.finrank ℚ K
variable {D : ℝ}

def cutoff (D : ℝ) (x : 𝓞 K) := max (D * normRatio x - 1) 0

theorem cutoff_nonneg (D : ℝ) (x : 𝓞 K) : 0 ≤ cutoff D x := le_max_right _ _

theorem cutoff_zero (D : ℝ) : cutoff D (0 : 𝓞 K) = 0 := by
  simp [cutoff,normRatio,fieldNorm]

theorem cutoff_balanced {x : 𝓞 K} (h : cutoff D x ≠ 0) :
    height x ^ d ≤ D * |fieldNorm x| := by
  have gt := lt_of_le_of_ne (cutoff_nonneg D x) h.symm
  have hi : 1 ≤ D * normRatio x :=
    (sub_pos.mp ((lt_max_iff.mp gt).resolve_right (lt_irrefl _))).le
  rw [← ratio_mul x,← mul_assoc]
  exact le_mul_of_one_le_left (pow_nonneg (height_nonneg _) _) hi

theorem cutoff_change (hd : 1 ≤ D) (x z : 𝓞 K) :
    |cutoff D x - cutoff D z| * height x ≤ D * (2 * (d:ℝ) * height (x-z)) := by
  refine (mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) (height_nonneg x)).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans hd),mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_change x z) (zero_le_one.trans hd)

def Covers (K : Type) [Field K] [NumberField K] (D : ℝ) :=
  1 ≤ D ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, 1 ≤ cutoff D (x*u.val)

theorem exists_cutoff (K : Type) [Field K] [NumberField K] : ∃ D : ℝ, Covers K D := by
  obtain ⟨B,pos,h⟩ := cone_height K
  refine ⟨2*B+1,by linarith,?_⟩
  intro x hx
  obtain ⟨u,b⟩ := h x hx
  have gt := height_pos (mul_ne_zero hx u.ne_zero)
  rw [← ratio_mul,← mul_assoc] at b
  have hi : 1 ≤ B * normRatio (x*u.val) := by
    apply le_of_mul_le_mul_right _ (pow_pos gt (Module.finrank ℚ K))
    rwa [one_mul]
  refine ⟨u,le_max_of_le_left ?_⟩
  linarith [(ratio_bounds (x*u.val)).1]

def orbitSum (D : ℝ) (x : 𝓞 K) := ∑' u : (𝓞 K)ˣ, cutoff D (x*u.val)

theorem orbit_invariant (D : ℝ) (x : 𝓞 K) (u : (𝓞 K)ˣ) :
    orbitSum D (x*u.val) = orbitSum D x := by
  simpa only [orbitSum,Equiv.coe_mulLeft,Units.val_mul,mul_assoc]
    using (Equiv.mulLeft u).tsum_eq (fun v : (𝓞 K)ˣ => cutoff D (x*v.val))

theorem cutoff_sum (hd : 1 ≤ D) {x : 𝓞 K} (h : cutoff D x ≠ 0) :
    orbitSum D x = ∑ u ∈ smallUnits K D, cutoff D (x*u.val) := by
  have hx : x ≠ 0 := fun e => h (e.symm ▸ cutoff_zero D)
  apply tsum_eq_sum
  intro u hu
  by_contra ne
  exact hu ((smallUnits_mem u D).mpr (unit_bound hx hd u (cutoff_balanced h) (cutoff_balanced ne)))

theorem cutoff_summable (hd : 1 ≤ D) (x : 𝓞 K) :
    Summable (fun u : (𝓞 K)ˣ => cutoff D (x*u.val)) := by
  by_cases z : x = 0
  · simp [z,cutoff_zero]
  let S := ((height_finite K (D*height x)).preimage
    ((mul_right_injective₀ z).comp Units.val_injective).injOn).toFinset
  apply summable_of_ne_finset_zero (s := S)
  intro u hu
  by_contra ne
  exact hu ((Set.Finite.mem_toFinset _).mpr (height_translate hd u (cutoff_balanced ne)))

theorem orbit_ge (h : Covers K D) {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ orbitSum D x := by
  obtain ⟨u,e⟩ := h.2 x hx
  exact e.trans ((cutoff_summable h.1 x).le_tsum u (fun v _ => cutoff_nonneg _ _))

end
end ACSP.PrimeSeries
