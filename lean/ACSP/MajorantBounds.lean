import ACSP.MajorantScale
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform bounds for the positive definite forms on compact sets

On the product of a compact set of lines with the unit sphere
the majorant has a strictly positive lower bound. The value on each
of finitely many basis vectors is bounded above as well.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Set Metric

theorem uniform_pos {L : Set Line} (cl : IsCompact L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ L, ∀ z : V, ‖z‖ = 1 → c ≤ majorant w z := by
  let S := L ×ˢ sphere (0:V) 1
  have cp : IsCompact S := cl.prod (isCompact_sphere _ _)
  by_cases e : S.Nonempty
  · obtain ⟨p,hp,m⟩ := cp.exists_isMinOn e continuous_majorant.continuousOn
    have u : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    refine ⟨majorant p.1 p.2,positive p.1 (by intro h; simp [h] at u),?_⟩
    intro w hw z hz
    exact m (show (w,z) ∈ S from ⟨hw,mem_sphere_zero_iff_norm.mpr hz⟩)
  exact ⟨1,one_pos,fun w hw z hz => (e ⟨(w,z),hw,mem_sphere_zero_iff_norm.mpr hz⟩).elim⟩

theorem rescale (w : Line) (z : V) (h : z ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ majorant w u = majorant w z / ‖z‖^2 := by
  let a : ℂ := (↑‖z‖ : ℂ)⁻¹
  have pos := norm_pos_iff.mpr h
  refine ⟨a • z, by simp [a,norm_smul,pos.ne'],?_⟩
  rw [majorant_smul,show Complex.normSq a = (‖z‖ ^ 2)⁻¹ by
    simp [a,Complex.normSq_ofReal,pow_two],inv_mul_eq_div]

theorem lower {L : Set Line} (cl : IsCompact L) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ L, ∀ z : V, c * ‖z‖ ^ 2 ≤ majorant w z := by
  obtain ⟨c,hc,h⟩ := uniform_pos cl
  refine ⟨c,hc,?_⟩
  intro w hw z
  by_cases e : z = 0
  · rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    have eq := majorant_smul w 0 0
    rw [zero_smul,map_zero,zero_mul] at eq
    exact eq.ge
  obtain ⟨u,hu,he⟩ := rescale w z e
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr e) 2)).mp ((h w hw u hu).trans_eq he)

def basisVec (j : Fin 3) : V := Pi.single j 1

theorem transfer_bound {K L : Set Line} (ck : IsCompact K) (cl : IsCompact L) :
    ∃ M : ℝ, ∀ v ∈ K, ∀ w ∈ L, ∀ j z,
      majorant w z = majorant v (basisVec j) → ‖z‖ ≤ M := by
  obtain ⟨c,hc,low⟩ := lower cl
  have compact := ck.prod (Set.finite_range basisVec).isCompact
  obtain ⟨B,b⟩ := (compact.image continuous_majorant).bddAbove
  refine ⟨Real.sqrt (B/c),?_⟩
  intro v hv w hw j z h
  have step : majorant v (basisVec j) ≤ B := b ⟨(v,basisVec j),⟨hv,⟨j,rfl⟩⟩,rfl⟩
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc,mul_comm]
  exact (low w hw z).trans (h.trans_le step)

end
end ACSP.Picard.NegativeLines
