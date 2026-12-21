import ACSP.SplitCoordinates

/-! # One split factor for all coefficients of the unary Weil representation

Conjugation by diag(c,1) changes the integral subgroup used for the
coefficient c, and leaves the determinant unchanged.
-/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Detection NumberField FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F P A T D : Type} [Field F] [NumberField F] [Field P] [TopologicalSpace P]
    [Group A] [TopologicalSpace A] [Group T] [NormedDivisionRing D]
    {e : T →* A} {ν : A →* 𝔸ᶠ[F]ˣ} {i : SL P →* T}
    {O : Subring P} {w : Factor Dˣ A}

namespace SplitCoordinates
variable (L : SplitCoordinates ν e i 1 w)

def dilation (c : Pˣ) : GL (Fin 2) P :=
  ⟨scale c,scale c⁻¹,by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [scale,Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [scale,Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

omit [TopologicalSpace P] in
theorem twist_conj (c : Pˣ) (g : SL P) :
    MulAut.conj (dilation c) (SpecialLinearGroup.toGL g) =
    SpecialLinearGroup.toGL (twist c g) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  exact Units.ext (scale_twist c g)

def coordinates (c : Pˣ) : Factor (GL (Fin 2) P) A where
  incl := L.v.incl.comp (MulAut.conj (dilation c)).symm.toMonoidHom
  proj := (MulAut.conj (dilation c)).toMonoidHom.comp L.v.proj
  left g := by
    change MulAut.conj _ (L.v.proj (L.v.incl ((MulAut.conj _).symm g))) = g
    rw [L.v.left,MulEquiv.apply_symm_apply]
  apart g x h := by
    change MulAut.conj (dilation c) (L.v.proj x) = 1 at h
    exact L.v.apart _ x ((map_eq_one_iff _ (MulAut.conj (dilation c)).injective).mp h)

theorem untwisted (g : SL P) : L.v.incl (SpecialLinearGroup.toGL g) = e (i g) := by
  have h : twist (1:Pˣ) g = g := by
    apply Subtype.ext
    change (change 1 g).val = g.val
    ext a b
    fin_cases a <;> fin_cases b <;> simp [change]
  simpa only [h] using L.atSL g

variable [IsTopologicalRing P]

def rescale (c : Pˣ) : SplitCoordinates ν e i c w where
  v := L.coordinates c
  atSL g := by
    change L.v.incl ((MulAut.conj (dilation c)).symm (SpecialLinearGroup.toGL (twist c g))) = _
    rw [← twist_conj,MulEquiv.symm_apply_apply,L.untwisted]
  norm := {
    p := L.norm.p
    field := L.norm.field
    support := fun _ => L.norm.support _
    det := by
      intro x
      rw [L.norm.det]
      change _ = L.norm.field (MulAut.conj (dilation c) (L.v.proj x)).val.det
      rw [← GeneralLinearGroup.val_det_apply,← GeneralLinearGroup.val_det_apply,
        MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det (L.v.proj x)),
        mul_inv_cancel_right] }
  inc := L.inc.comp ((continuous_const.mul continuous_id).mul continuous_const)
  pr := (continuous_const.mul L.pr).mul continuous_const
  vw x := by
    change MulAut.conj (dilation c) (L.v.proj (w.incl x)) = 1
    rw [L.vw,map_one]
  wv _ := L.wv _

end SplitCoordinates
end
end ACSP.ClassSet
