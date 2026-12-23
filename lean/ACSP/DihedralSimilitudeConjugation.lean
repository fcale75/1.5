import ACSP.DihedralFrameSimilitude

/-! # Conjugation by the scalar similitude is an automorphism on rational points -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {b : D} (nb : b ≠ 0) {p : ℕ} (mult : star b * b = (p : D))

include mult in
theorem scale_normalizes (g : V ≃ₗ[Dᵐᵒᵖ] V) :
    g ∈ H.group ↔ MulAut.conj (A.similitude nb) g ∈ H.group := by
  let s := A.similitude nb
  have e (x : V) : MulAut.conj s g (s x) = s (g x) := by
    rw [MulAut.conj_apply,LinearEquiv.mul_apply,LinearEquiv.mul_apply]
    exact congrArg (fun z => s (g z)) (s.symm_apply_apply x)
  constructor
  · intro h x y
    obtain ⟨a,rfl⟩ := s.surjective x
    obtain ⟨c,rfl⟩ := s.surjective y
    change H.h (MulAut.conj s g (s a)) (MulAut.conj s g (s c)) = H.h (s a) (s c)
    rw [e,e]
    unfold s
    rw [A.scale_form nb mult,A.scale_form nb mult,h a c]
  intro h x y
  have t := h (s x) (s y)
  rw [e,e] at t
  unfold s at t
  rw [A.scale_form nb mult,A.scale_form nb mult] at t
  have nz : (p : Dᵐᵒᵖ) ≠ 0 := by
    rw [← op_natCast,← mult]
    simpa using mul_ne_zero (show star b ≠ 0 by simpa using nb) nb
  exact mul_left_cancel₀ nz t

include mult in
theorem conjugate_group :
    H.group.map (MulAut.conj (A.similitude nb)).toMonoidHom = H.group := by
  ext g
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact (A.scale_normalizes nb mult h).mp hh
  intro hg
  obtain ⟨h,rfl⟩ := (MulAut.conj (A.similitude nb)).surjective g
  exact ⟨h,(A.scale_normalizes nb mult h).mpr hg,rfl⟩

def conjugationBy (mult : star b * b = (p : D)) : H.group ≃* H.group :=
  ((MulAut.conj (A.similitude nb)).subgroupMap H.group).trans
    (MulEquiv.subgroupCongr (A.conjugate_group nb mult))

theorem conjugation_apply (mult : star b * b = (p : D)) (g : H.group) (x : V) :
    (A.conjugationBy nb mult g).val (A.similitude nb x) = A.similitude nb (g.val x) := by
  change A.similitude nb (g.val ((A.similitude nb).symm (A.similitude nb x))) = _
  rw [LinearEquiv.symm_apply_apply]

end
end ACSP.Hermitian.Form.UnitPair.Frame
