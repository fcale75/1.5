import ACSP.WeilIntegralBall

/-!
# Normalizing a smooth additive character

The annihilator of the ring of integers is closed, contains a ball
and is bounded by the norm of any element on which the character
is nontrivial. An element of maximal norm generates it.
-/
namespace ACSP.Sp.Parameter
open Filter Topology
noncomputable section
variable {P k : Type} [NontriviallyNormedField P] [ProperSpace P] [Field k]
    {ψ : Multiplicative P →* kˣ} {O : Subring P}

def scaled (ψ : Multiplicative P →* kˣ) (c : P) : Multiplicative P →* kˣ where
  toFun a := ψ (.ofAdd (c*a.toAdd))
  map_one' := by simp
  map_mul' a b := by simp [mul_add]

theorem conductor_scale (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1)
    (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) : ∃ c : Pˣ, SelfDual O (scaled ψ c.val) := by
  let S := {c : P | ∀ x ∈ O, ψ (.ofAdd (c*x)) = 1}
  obtain ⟨t,ht⟩ := nt
  have closed : IsClosed S := by
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      (lc.comp_continuous (continuous_id.mul (continuous_const (y := x)))).isClosed_fiber 1
  have cp : IsCompact S := by
    apply (isCompact_closedBall (0:P) ‖t‖).of_isClosed_subset closed
    intro c hc
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! gt
    have pos := (norm_nonneg _).trans_lt gt
    have mem : t/c ∈ O := by
      rw [ball,norm_div,div_le_one pos]
      exact gt.le
    exact ht (by simpa only [mul_div_cancel₀ _ (norm_pos_iff.mp pos)] using hc (t/c) mem)
  have nb : {x : P | ψ (.ofAdd x) = 1} ∈ 𝓝 (0:P) :=
    (lc.isOpen_fiber 1).mem_nhds (by simp)
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp nb
  obtain ⟨y,py,ly⟩ := NormedField.exists_norm_lt P ep
  have sy : y ∈ S := by
    intro x hx
    apply sub
    rw [Metric.mem_ball,dist_zero_right,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ((ball x).mp hx)) ly
  obtain ⟨c,hc,top⟩ := cp.exists_isMaxOn ⟨y,sy⟩ continuous_norm.continuousOn
  have pc : 0 < ‖c‖ := py.trans_le (top sy)
  refine ⟨Units.mk0 c (norm_pos_iff.mp pc),hc,fun a h => ?_⟩
  have mem : c*a ∈ S := fun x hx => by rw [mul_assoc]; exact h x hx
  have le : ‖c*a‖ ≤ ‖c‖ := top mem
  rw [norm_mul] at le
  exact (ball a).mpr ((mul_le_mul_iff_right₀ pc).mp (by rwa [mul_one]))

variable [CharZero P] [CharP k 2] {I : Type} [Fintype I] [DecidableEq I]

theorem weil_of_character (i : I) (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P))
    (half : (2:P)⁻¹ ∈ O) (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) :
    ∃! ν : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P,
      Covariant lc ν ∧ ∀ f, IsLocallyConstant (fun g => ν g f) := by
  obtain ⟨c,h⟩ := conductor_scale ball lc nt
  have A : Integral O := ⟨fun x => (ball x).mp,op⟩
  obtain ⟨φ,hφ⟩ := A.exists_ball k I
  have D : Datum O (A.constant h) φ := ⟨A.nontrivial h,h,half,hφ⟩
  have rel (x : P) : ψ (.ofAdd x) = scaled ψ c.val (.ofAdd (c.inv*x)) := by
    change _ = ψ (.ofAdd (c.val*(c.inv*x)))
    rw [← mul_assoc,c.val_inv,one_mul]
  have cov := (D.covariance i).rescale (lc' := lc) c⁻¹ rel
  exact ⟨_,⟨cov,fun f => (D.smooth i f).comp_continuous (continuous_change c⁻¹)⟩,
    fun _ h' => h'.1.unique cov nt φ hφ.one⟩

end
end ACSP.Sp.Parameter
