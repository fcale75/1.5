import ACSP.WeilParameter
import ACSP.Duality
import ACSP.DivisionOrder

/-!
# All smooth nontrivial additive characters

For a value ψ(t) different from one, ψ(t·) has the following property.
If it is trivial on z times the unit ball, then z is integral. Otherwise
we can test at z⁻¹. This suffices to use compact character duality.
-/
namespace ACSP.Sp.Parameter
open OddDivision
noncomputable section
variable {P k I : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
    [ProperSpace P] [Field k] {ψ χ : Multiplicative P →* kˣ}

theorem parameter (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ a, ψ (.ofAdd a) ≠ 1) (lc' : IsLocallyConstant (fun a : P => χ (.ofAdd a)))
    (nt' : ∃ a, χ (.ofAdd a) ≠ 1) : ∃ c : Pˣ, ∀ x, χ (.ofAdd x) = ψ (.ofAdd (c.val*x)) := by
  obtain ⟨t,ht⟩ := nt
  let f (z : P) := ψ (.ofAdd (t*z))
  have cp : IsCompact (order P : Set P) := by
    have eq : (order P : Set P) = Metric.closedBall (0:P) 1 := by
      ext z
      change ‖z‖ ≤ 1 ↔ _
      rw [Metric.mem_closedBall,dist_zero_right]
    rw [eq]
    exact isCompact_closedBall _ _
  have : CompactSpace (order P) := isCompact_iff_compactSpace.mp cp
  have conductor (z : P) (kill : ∀ u : order P, f (z * u.val) = 1) : z ∈ order P := by
    change ‖z‖ ≤ 1
    by_contra! big
    have nz := norm_pos_iff.mp (zero_lt_one.trans big)
    have inv : z⁻¹ ∈ order P := by
      change ‖z⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ big.le
    exact ht (by simpa only [f,mul_inv_cancel₀ nz,mul_one] using kill ⟨z⁻¹,inv⟩)
  obtain ⟨a,pos,small⟩ := NormedField.exists_norm_lt_one P
  obtain ⟨b,hb⟩ := Duality.represent (order P) f (fun z => χ (.ofAdd z))
    (lc.comp_continuous (continuous_const.mul continuous_id))
    (fun x y => by simp [f,mul_add]) lc' (fun x y => by simp)
    conductor (norm_pos_iff.mp pos) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small)
  have eq (x : P) : χ (.ofAdd x) = ψ (.ofAdd (t*b*x)) := by rw [hb,mul_assoc]
  have nz : t*b ≠ 0 := by
    obtain ⟨x,hx⟩ := nt'
    intro e
    apply hx
    rw [eq,e,zero_mul,ofAdd_zero,map_one]
  exact ⟨Units.mk0 _ nz,eq⟩

variable [Fintype I] [DecidableEq I] [CharZero P]
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {lc' : IsLocallyConstant (fun a : P => χ (.ofAdd a))}
    {ω ω' : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}

theorem all_characters (h : Covariant lc ω) (h' : Covariant lc' ω')
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (nt' : ∃ t, χ (.ofAdd t) ≠ 1)
    (φ : Test k I P) (one : φ.val 0 = 1) :
    ∃ c : Pˣ, ω' = ω.comp (change c).toMonoidHom := by
  obtain ⟨c,rel⟩ := parameter lc nt lc' nt'
  exact ⟨c,change_character h h' nt' φ one c rel⟩

end
end ACSP.Sp.Parameter
