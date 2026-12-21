import ACSP.TwoAxisOrbits
import ACSP.AxisCenter

/-! # Generation by the centralizers of two vector stabilizers -/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
    {σ : F →+* ℝ} {i j : I}
local notation "H" => B.hermitian d
local notation "e" => Pi.basisFun D I

variable [CharZero D]

theorem two_axes_normal_generation (hd : B.definite) (norm : B.NormTheorem)
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ l, 0 < ν (d l).val)
    (M : Subgroup (H).group) [M.Normal]
    (sub : ∀ l, l = i ∨ l = j → ∀ t, (∀ h ∈ B.vectorFixer d l, Commute h t) → t ∈ M) :
    M = ⊤ := by
  by_cases iso : ∃ z, (H).h z z = 0 ∧ z ≠ 0
  · refine (Isotropic.normal B d iso M inferInstance).resolve_left ?_
    intro cen
    have ne : j ≠ i := by rintro rfl; exact lt_asymm neg pos
    let u : unitary D := ⟨-1,by simp [unitary]⟩
    have nu : u ≠ 1 := by
      intro h
      have eq : (-1 : D) = 1 := congrArg Subtype.val h
      norm_num at eq
    exact B.axis_noncentral d ne nu (cen (sub j (.inr rfl) _ fun h hh =>
      (B.axis_commute d j u h hh).symm))
  apply HasSteps.full
  intro w a c p
  by_cases nw : w = 0
  · have id : p.element = 1 := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      rw [p.apply,nw,smul_zero,sub_zero]
      rfl
    rw [id]
    exact M.one_mem
  obtain ⟨l,hl,g,b,nb,eq⟩ := B.two_axes d hd norm neg pos other w (fun h => iso ⟨w,h,nw⟩)
  suffices mem : g⁻¹ * p.element * g ∈ M by
    simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using
      (Subgroup.Normal.conj_mem (inferInstance : M.Normal) _ mem g)
  apply sub l hl
  intro h hh
  let k := g*h*g⁻¹
  have hit : k.val (b • w) = b • w := by
    rw [← eq]
    change g.val (h.val (g.val.symm (g.val ((e) l)))) = _
    rw [LinearEquiv.symm_apply_apply,show h.val ((e) l) = (e) l from hh]
  rw [map_smul] at hit
  have fixed : k.val w = w := by
    simpa only [smul_smul,inv_mul_cancel₀ nb,one_smul] using
      congrArg (fun v : I → D => b⁻¹ • v) hit
  have cmt : k * p.element = p.element * k := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change k.val (p.element.val x) = p.element.val (k.val x)
    have pair := k.property x w
    rw [fixed] at pair
    rw [p.apply,map_sub,map_smul,fixed,p.apply,pair]
  have cm := congrArg (fun u => g⁻¹ * u * g) cmt
  change h * (g⁻¹ * p.element * g) = g⁻¹ * p.element * g * h
  simpa only [k,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using cm

end
end ACSP.Hermitian.QuaternionModel
