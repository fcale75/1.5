import ACSP.PositiveLevel

/-! # Positive levels parametrized by a second space -/
namespace ACSP.TwoCharts
noncomputable section
open Metric Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type} [TopologicalSpace W]

theorem simply_prod {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [SimplyConnectedSpace W] : SimplyConnectedSpace (X × W) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance,?_⟩
  intro x y p q
  let h := (SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)).some
  let k := (SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd)).some
  exact ⟨{
    toFun := fun z => (h z,k z)
    continuous_toFun := h.continuous.prodMk k.continuous
    map_zero_left := fun t => Prod.ext (h.map_zero_left t) (k.map_zero_left t)
    map_one_left := fun t => Prod.ext (h.map_one_left t) (k.map_one_left t)
    prop' := fun t z hz => Prod.ext (h.eq_fst t hz) (k.eq_fst t hz) }⟩

variable (A : PositiveForm V) (s : W → ℝ)

abbrev PositiveForm.family := {x : V × W // A.q x.1 = s x.2}

def PositiveForm.rescale (c : Continuous s) (pos : ∀ w, 0 < s w) :
    A.family s ≃ₜ A.level × W where
  toFun z := (⟨(Real.sqrt (s z.val.2))⁻¹ • z.val.1,by
    rw [A.scale,inv_pow,Real.sq_sqrt (pos _).le,z.property,inv_mul_cancel₀ (pos _).ne']⟩,z.val.2)
  invFun z := ⟨(Real.sqrt (s z.2) • z.1.val,z.2),by
    dsimp only
    rw [A.scale,Real.sq_sqrt (pos _).le,z.1.property,mul_one]⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne',one_smul]
  right_inv z := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    dsimp only
    rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr (pos _)).ne',one_smul]
  continuous_toFun := by
    have a : Continuous (fun z : A.family s => z.val.1) := continuous_subtype_val.fst
    have b : Continuous (fun z : A.family s => z.val.2) := continuous_subtype_val.snd
    exact ((((c.comp b).sqrt.inv₀ (fun _ => (Real.sqrt_pos.mpr (pos _)).ne')).smul a).subtype_mk
      _).prodMk b
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((c.comp continuous_snd).sqrt).smul
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd

end
end ACSP.TwoCharts
