import ACSP.ProductSquareRoot

namespace ACSP.RealProduct
open NormedSpace ContinuousLinearMap Topology Filter Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" => (E →L[ℝ] E)
local notation "B" => (E →L[ℝ] E →L[ℝ] E)


def flow (a : A) (t : ℝ) : A := exp (t • a)

theorem flow_zero (a : A) : flow a 0 = 1 := by rw [flow,zero_smul,exp_zero]
theorem flow_one (a : A) : flow a 1 = exp a := by rw [flow,one_smul]

variable [CompleteSpace E]
local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

theorem flow_add (a : A) (s t : ℝ) : flow a (s+t) = flow a s * flow a t := by
  unfold flow
  rw [add_smul,exp_add_of_commute (((Commute.refl a).smul_left s).smul_right t)]

theorem flow_cont : Continuous (fun p : A × ℝ => flow p.1 p.2) :=
  exp_continuous.comp (continuous_snd.smul continuous_fst)

def times (m : B) (a : A) : AddSubgroup ℝ where
  carrier := {t | Preserves m (flow a t)}
  zero_mem' := by change Preserves m (flow a 0); rw [flow_zero]; exact fun _ _ => rfl
  add_mem' := by
    intro s t hs ht
    change Preserves m (flow a (s+t))
    rw [flow_add]
    intro x y
    change flow a s (flow a t (m x y)) = _
    rw [ht x y,hs]
    rfl
  neg_mem' := by
    intro t h x y
    have cancel (s : ℝ) (z : E) : flow a s (flow a (-s) z) = z := by
      change (flow a s * flow a (-s)) z = z
      rw [← flow_add,add_neg_cancel,flow_zero]
      rfl
    have eq := congrArg (flow a (-t)) (h (flow a (-t) x) (flow a (-t) y))
    rw [cancel,cancel] at eq
    have inv := cancel (-t) (m (flow a (-t) x) (flow a (-t) y))
    rw [neg_neg] at inv
    exact eq.symm.trans inv

theorem times_closed (m : B) (a : A) : IsClosed (times m a : Set ℝ) := by
  have ct : Continuous (flow a) := flow_cont.comp (continuous_const.prodMk continuous_id)
  change IsClosed {t | ∀ x y, flow a t (m x y) = m (flow a t x) (flow a t y)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (ct.clm_apply continuous_const)
    ((m.continuous.comp (ct.clm_apply continuous_const)).clm_apply (ct.clm_apply continuous_const))

theorem flow_preserves :
    ∀ᶠ a : A in 𝓝 0, ∀ m : B, Preserves m (exp a) → ∀ t, Preserves m (flow a t) := by
  have h : Tendsto exp (𝓝 (0:A)) (𝓝 1) := by
    simpa only [exp_zero] using (exp_continuous.tendsto (0:A))
  obtain ⟨δ,hd,small⟩ := Metric.mem_nhds_iff.mp (h.eventually root_near_one)
  filter_upwards [Metric.ball_mem_nhds (0:A) hd] with a ha
  intro m ok
  have mem (n : ℕ) : ((1/2 : ℝ)^n) ∈ times m a := by
    induction n with
    | zero =>
      change Preserves m (flow a _)
      rwa [pow_zero,flow_one]
    | succ n ih =>
      let r := (1/2 : ℝ)^(n+1)
      have hr : r + r = (1/2 : ℝ)^n := by unfold r; rw [pow_succ]; ring
      have near : r • a ∈ Metric.ball (0:A) δ := by
        rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (show 0 ≤ r by unfold r; positivity)]
        rw [Metric.mem_ball,dist_zero_right] at ha
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a)
          (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))) ha
      apply small near m
      change Preserves m (flow a r * flow a r)
      rw [← flow_add,hr]
      exact ih
  have dense : Dense (times m a : Set ℝ) := by
    apply AddSubgroup.dense_of_not_isolated_zero
    intro ε he
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
    exact ⟨_,mem n,by positivity,hn⟩
  intro t
  change t ∈ (times m a : Set ℝ)
  rw [← (times_closed m a).closure_eq]
  exact dense t

end
end ACSP.RealProduct
