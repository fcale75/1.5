import ACSP.DivisionOrderRadical
import ACSP.WildConstituent

/-! # The normalized level of an irreducible representation of Dˣ

The ramification index of the maximal order over the base field is two.
Consequently the subgroup 1 + P^(j+1) tests normalized level j/2. -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open WithZero ClassSet Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]


theorem order.greatest_compact [ProperSpace D] :
    IsGreatest {S : Subring D | IsCompact (S : Set D)} (order D) := by
  constructor
  · have eq : (order D : Set D) = Metric.closedBall 0 1 := by
      ext x
      rw [Metric.mem_closedBall,dist_zero_right]
      rfl
    change IsCompact (order D : Set D)
    rw [eq]
    exact isCompact_closedBall _ _
  intro S (hS : IsCompact (S : Set D)) x hx
  change ‖x‖ ≤ 1
  by_contra! gt
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨n,hn⟩ := (pow_unbounded_of_one_lt b gt)
  exact hn.not_ge ((norm_pow x n) ▸ (show ‖x^n‖ ≤ b from hb _ (S.pow_mem hx n)))

/-- The level defined solely by the radical of the ring of integers. -/
def radicalLevels {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    (τ : Dˣ →* E ≃ₗ[k] E) : Set ℕ :=
  {j | ∃ x : E, x ≠ 0 ∧ ∀ u : Dˣ, (∃ z ∈ smallIdeal D ^ (j+1), u.val = 1 + z.val) →
    τ u x = x}

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = C.absolute x)


include norm in
theorem smallIdeal.ramification (π : (v.adicCompletion F)ˣ)
    (hπ : Valued.v π.val = exp (-1 : ℤ)) :
    ∃ z : order D, z.val = algebraMap (v.adicCompletion F) D π.val ∧
      smallIdeal D ^ 2 = Ideal.span {z} := by
  let z := algebraMap (v.adicCompletion F) D π.val
  have hz : Valued.v (C.nrd z) = exp (-(2:ℤ)) := by
    rw [show C.nrd z = π.val^2 from C.nrd_field _,map_pow,hπ,pow_two,← exp_add]
    rfl
  have nz : z ≠ 0 := (map_ne_zero (algebraMap (v.adicCompletion F) D)).mpr π.ne_zero
  have small : ‖z‖ < ‖(1:D)‖ := by
    rw [← reduced_lt C norm,hz,show C.nrd 1 = 1 by simp [nrd],map_one,
      ← exp_zero (M := ℤ),exp_lt_exp]
    decide
  rw [norm_one] at small
  let w : order D := ⟨z,small.le⟩
  refine ⟨w,rfl,?_⟩
  ext x
  rw [smallIdeal.power C norm,span_iff_size (z := w) nz]
  change Valued.v (C.nrd x.val) ≤ exp (-(2:ℤ)) ↔ ‖x.val‖ ≤ ‖z‖
  rw [← hz,← not_lt, reduced_lt C norm,not_lt]

include norm in
theorem smallIdeal.congruence (n : ℕ) (u : Dˣ) :
    (∃ z ∈ smallIdeal D ^ n, u.val = 1 + z.val) ↔
      Valued.v (C.nrd (u.val - 1)) ≤ exp (-(n:ℤ)) := by
  constructor
  · rintro ⟨z,mem,e⟩
    rw [e,add_sub_cancel_left]
    exact (smallIdeal.power C norm n z).mp mem
  intro h
  have le : ‖u.val - 1‖ ≤ 1 := by
    rw [← norm_one (α := D),← not_lt,← reduced_lt C norm,not_lt,
      show C.nrd 1 = 1 by simp [nrd],map_one]
    apply h.trans
    rw [← exp_zero (M := ℤ),exp_le_exp]
    omega
  exact ⟨⟨u.val - 1,le⟩,(smallIdeal.power C norm n _).mpr h,by simp⟩

include norm in
theorem radicalLevels_eq {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    (τ : Dˣ →* E ≃ₗ[k] E) : radicalLevels τ = divisionLevels C τ := by
  unfold radicalLevels divisionLevels
  simp only [smallIdeal.congruence C norm,Nat.cast_add,Nat.cast_one,neg_add,sub_eq_add_neg]

include norm in
theorem normalized_level_iff {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    (τ : Dˣ →* E ≃ₗ[k] E) (d : ℚ) :
    IsLeast (depthSet C τ) d ↔ ∃ j, IsLeast (radicalLevels τ) j ∧ d = (j:ℚ)/2 := by
  rw [radicalLevels_eq C norm]
  constructor
  · exact least_division_level C τ
  rintro ⟨j,hj,rfl⟩
  refine ⟨(divisionLevels_iff C τ j).mp hj.1,?_⟩
  intro r hr
  have pos : 0 ≤ r := hr.1
  have test : ⌊2*r⌋₊ ∈ divisionLevels C τ := by
    rw [divisionLevels_iff]
    obtain ⟨_,x,nx,hx⟩ := hr
    refine ⟨by positivity,x,nx,?_⟩
    rintro u ⟨i,ei,hi⟩
    have lt : ⌊2*r⌋₊ < i := by exact_mod_cast (show (⌊2*r⌋₊:ℚ) < i by linarith)
    exact hx u ⟨i,ei,(Nat.floor_lt (by positivity : 0 ≤ 2*r)).mp lt⟩
  have le : (j:ℚ) ≤ ⌊2*r⌋₊ := by exact_mod_cast hj.2 test
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*r)]

end
end ACSP.OddDivision
