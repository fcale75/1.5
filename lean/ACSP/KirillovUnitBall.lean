import ACSP.KirillovBallCut

/-! # A ball indicator on which the central character is trivial -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

theorem torus_continuous :
    Continuous (fun x : Pˣ × Pˣ => torus x.1 x.2) := by
  have ct : Continuous (fun x : Pˣ × Pˣ => ![x.1,x.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have diag : Continuous (Picard.diagGL (F := P) (J := Fin 2)) := by
    apply Units.continuous_iff.mpr
    exact ⟨(continuous_pi fun a => Units.continuous_val.comp (continuous_apply a)).matrix_diagonal,
      (continuous_pi fun a => Units.continuous_val.comp (continuous_apply a).inv).matrix_diagonal⟩
  exact diag.comp ct

theorem normalized_value [Nontrivial Y] : ∃ y, M.f y 1 = 1 := by
  obtain ⟨x,nx⟩ := exists_ne (0:Y)
  obtain ⟨t,nt⟩ : ∃ t, M.f x t ≠ 0 := by
    by_contra! vanish
    exact nx (M.inj (by rw [map_zero]; exact funext vanish))
  refine ⟨(M.f x t)⁻¹ • τ (torus t 1) x,?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,M.diag,one_mul,inv_mul_cancel₀ nt]

theorem near_one (sm : Smooth τ) {y : Y} (hy : M.f y 1 = 1) :
    ∀ᶠ t : Pˣ in 𝓝 1, M.f y t = 1 ∧ M.ω t = 1 := by
  have h := (sm y).comp_continuous (torus_continuous (P := P))
  have e : torus (1:Pˣ) 1 = 1 := by
    apply Units.ext
    rw [torus_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  filter_upwards [(h.comp_continuous (continuous_id.prodMk (continuous_const (y := (1:Pˣ))))).eventually_eq 1,
    (h.comp_continuous (continuous_id.prodMk continuous_id)).eventually_eq 1] with t ht hc
  change τ (torus t 1) y = τ (torus 1 1) y at ht
  change τ (torus t t) y = τ (torus 1 1) y at hc
  have a := congrArg (fun z => M.f z 1) ht
  have b := congrArg (fun z => M.f z 1) hc
  simp only [e,map_one,show (1 : Y ≃ₗ[ℂ] Y) y = y from rfl,M.diag,one_mul,M.center,map_smul,
    Pi.smul_apply,smul_eq_mul,hy,mul_one] at a b
  exact ⟨a,Units.ext b⟩

variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem ball (sm : Smooth τ) :
    ∃ (d : Pˣ) (x : Y), ‖d.val‖ ≤ 1 ∧
      (∀ t : Pˣ, M.f x t = if ‖t.val-1‖ < ‖d.val‖ then 1 else 0) ∧
      (∀ t : Pˣ, ‖t.val-1‖ < ‖d.val‖ → M.ω t = 1) := by
  obtain ⟨y,hy⟩ := M.normalized_value
  have near : {t : Pˣ | M.f y t = 1 ∧ M.ω t = 1} ∈ 𝓝 1 := M.near_one sm hy
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap,Filter.mem_comap] at near
  obtain ⟨S,hS,sub⟩ := near
  obtain ⟨δ,pos,bd⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) M.small).eventually
    (gt_mem_nhds pos)).exists
  let d := p^n
  have eq : ‖d.val‖ = ‖p.val‖^n := by rw [show d = p^n from rfl,Units.val_pow_eq_pow_val,norm_pow]
  have good (t : Pˣ) (h : ‖t.val-1‖ < ‖d.val‖) : M.f y t = 1 ∧ M.ω t = 1 := by
    apply sub
    apply bd
    rw [Metric.mem_ball,dist_eq_norm,Units.val_one]
    exact h.trans (eq.trans_lt hn)
  obtain ⟨x,hx⟩ := M.cut sm y d
  refine ⟨d,x,eq.trans_le (pow_le_one₀ (norm_nonneg _) M.small.le),?_,fun t ht => (good t ht).2⟩
  intro t
  rw [hx]
  split
  · exact (good t (by assumption)).1
  rfl

end Model
end
end ACSP.ClassSet.Kirillov
