import ACSP.SingleDenominator

/-!
# A rational scalar approximating a single local component

Impose any required smallness away from v by one integral factor.
Then approximate at v with a denominator supported at v.
-/
namespace ACSP.Arithmetic.SplitApprox
open Topology NumberField IsDedekindDomain Filter Hermitian HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "j" => algebraMap (𝓞 F) F

theorem small_multiplier (U : Set K) (h : U ∈ 𝓝 0) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ ∀ t ∈ v.adicCompletionIntegers F, (σ) ((j) b) * t ∈ U := by
  obtain ⟨a,na,ha,_⟩ := prime_power v
  have lt : ‖(σ) ((j) a)‖ < 1 := (FinitePlace.norm_lt_one_iff_mem F v _).mpr ha
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).eventually
    (Metric.ball_mem_nhds 0 pos) |>.exists
  rw [dist_zero_right] at hn
  refine ⟨a^n,pow_ne_zero n na,fun t ht => sub ?_⟩
  have one : ‖t‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ht
  rw [Metric.mem_ball,dist_zero_right,norm_mul,map_pow,map_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) one).trans_lt hn

theorem small_everywhere (S : Set Pl) (fin : S.Finite) (U : ∀ w : Pl, Set (w.adicCompletion F))
    (h : ∀ w ∈ S, U w ∈ 𝓝 0) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ ∀ w ∈ S, ∀ t ∈ w.adicCompletionIntegers F,
      algebraMap F (w.adicCompletion F) ((j) b) * t ∈ U w := by
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert w S _ _ ih =>
    obtain ⟨b,nb,hb⟩ := small_multiplier w _ (h w (Set.mem_insert _ _))
    obtain ⟨a,na,ha⟩ := ih fun u hu => h u (Set.mem_insert_of_mem _ hu)
    refine ⟨b*a,mul_ne_zero nb na,fun u hu t ht => ?_⟩
    rw [map_mul,map_mul]
    rcases hu with rfl|hu
    · rw [mul_assoc]
      exact hb _ ((u.adicCompletionIntegers F).toSubring.mul_mem
        (coe_algebraMap_mem (𝓞 F) F u a) ht)
    rw [mul_comm _ (algebraMap F (u.adicCompletion F) ((j) a)),mul_assoc]
    exact ha u hu _ ((u.adicCompletionIntegers F).toSubring.mul_mem
      (coe_algebraMap_mem (𝓞 F) F u b) ht)

theorem supported (S : Set Pl) (fin : S.Finite) (U : ∀ w : Pl, Set (w.adicCompletion F))
    (atv : U v ∈ 𝓝 1) (away : ∀ w ∈ S, w ≠ v → U w ∈ 𝓝 0) :
    ∃ x : F, (σ) x ∈ U v ∧
      (∀ w ∈ S, w ≠ v → algebraMap F (w.adicCompletion F) x ∈ U w) ∧
      ∀ w : Pl, w ≠ v → algebraMap F (w.adicCompletion F) x ∈ w.adicCompletionIntegers F := by
  obtain ⟨b,nb,hb⟩ := small_everywhere (S \ {v}) fin.sdiff U (fun w hw => away w hw.1 hw.2)
  obtain ⟨V,sub,op,one⟩ := mem_nhds_iff.mp atv
  have nz := (map_ne_zero (σ)).mpr ((map_ne_zero_iff (j) (IsFractionRing.injective _ _)).mpr nb)
  obtain ⟨y,hy,int⟩ := scalar v _ (op.preimage (continuous_const.mul continuous_id :
    Continuous (fun z : K => (σ) ((j) b) * z))) ⟨((σ) ((j) b))⁻¹,by
      simp only [Set.mem_preimage,Pi.mul_apply,mul_inv_cancel₀ nz]; exact one⟩
  refine ⟨(j) b * y,sub (by rw [map_mul]; exact hy),fun w hw ne => ?_,fun w ne => ?_⟩
  · rw [map_mul]
    exact hb w ⟨hw,ne⟩ _ (int w ne)
  rw [map_mul]
  exact (w.adicCompletionIntegers F).toSubring.mul_mem (coe_algebraMap_mem (𝓞 F) F w b) (int w ne)

end
end ACSP.Arithmetic.SplitApprox
