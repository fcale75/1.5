import ACSP.FullSurfaceLevel

/-! # The full principal levels shrink to the identity

The matrix entries and the multiplier are treated separately. One
must check the inverse matrix as well in the topology on GL.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Filter Topology
open scoped Matrix
noncomputable section
variable {I : Type} {t : ℕ} [Fact t.Prime]
local notation "O" => PadicInt.subring t

variable {r : ℕ → ℕ} (hr : ∀ n, n ≤ r n)

include hr in
theorem principal_scalar (x : ℕ → O) :
    Tendsto (fun n => (t : ℚ_[t])^(2*r n+2) * (x n).val) atTop (𝓝 0) := by
  have high : Tendsto (fun n => 2*r n+2) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by have := hr n; change n ≤ _; omega) tendsto_id
  apply squeeze_zero_norm _ (tendsto_zero_iff_norm_tendsto_zero.mp ((padic_lim t).comp high))
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((x n).property)

include hr in
theorem principal_matrix (A : ℕ → GL (Fin 3) ℚ_[t])
    (hA : ∀ n, ∃ X : Mat O, (A n).val = entry ((t:O)^(2*r n+2)) X) :
    Tendsto (fun n => (A n).val) atTop (𝓝 (1 : Mat ℚ_[t])) := by
  choose X e using hA
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [e,entry_val,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Subring.coe_pow,
    Subring.coe_natCast,RingHom.mapMatrix_apply,Matrix.map_apply,Subring.subtype_apply]
  simpa only [add_zero] using (principal_scalar hr (fun n => X n i j)).const_add
    ((1 : Mat ℚ_[t]) i j)

include hr in
theorem deep_limit (g : ℕ → GroupAt ℚ_[t] I) (h : ∀ n, Deep (r n) (g n)) :
    Tendsto g atTop (𝓝 1) := by
  have scalar : Tendsto (fun n => (g n).1) atTop (𝓝 1) := by
    apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    choose x e using fun n => (h n).1
    simp only [Function.comp_def,e,Units.val_one,Subring.subtype_apply,Subring.coe_add,
      Subring.coe_mul,Subring.coe_one,Subring.coe_pow,Subring.coe_natCast]
    simpa only [add_zero] using (principal_scalar hr x).const_add 1
  have matrix : Tendsto (fun n => (g n).2) atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let A := fun n => (g n).2 i
    have ha (n) : ∃ X : Mat O, (A n).val = entry ((t:O)^(2*r n+2)) X := (h n).2 i
    have hb (n) : ∃ X : Mat O, ((A n)⁻¹).val = entry ((t:O)^(2*r n+2)) X := by
      obtain ⟨X,hX⟩ := ha n
      exact entry_inv (invertible t (2*r n+1)) (A n) _ hX
    apply Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff.mpr
    exact (principal_matrix hr A ha).prodMk_nhds
      (MulOpposite.opHomeomorph.continuous.continuousAt.tendsto.comp
        (principal_matrix hr (fun n => (A n)⁻¹) hb))
  exact scalar.prodMk_nhds matrix

theorem deep_small {U : Set (GroupAt ℚ_[t] I)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ n : ℕ in atTop, ∀ g, Deep n g → g ∈ U := by
  by_contra bad
  rw [eventually_atTop] at bad
  push Not at bad
  choose r hr g hg out using bad
  obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, g n ∈ U from deep_limit hr g hg hu).exists
  exact out n hn

end
end ACSP.Picard.Sim
