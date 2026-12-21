import ACSP.NormalizedForm

/-!
# The effect of a change of basis on the rational group
-/
namespace ACSP.Hermitian
open Module
noncomputable section

namespace Form
variable {D V W : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    [AddCommGroup W] [Module D W] {H : Form D V} {L : Form D W}
    (f : V ≃ₗ[D] W) (h : ∀ x y, L.h (f x) (f y) = H.h x y)

include h in
theorem symm_preserves (x y : W) : H.h (f.symm x) (f.symm y) = L.h x y := by
  rw [← h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

def transport (h : ∀ x y, L.h (f x) (f y) = H.h x y) (g : H.group) : L.group :=
  ⟨(f.symm.trans g.val).trans f,by
    intro x y
    change L.h (f (g.val (f.symm x))) (f (g.val (f.symm y))) = _
    rw [h,g.property,symm_preserves f h]⟩

theorem transport_apply (g : H.group) (x : W) :
    (transport f h g).val x = f (g.val (f.symm x)) := rfl

theorem transport_inverse (g : H.group) :
    transport f.symm (symm_preserves f h) (transport f h g) = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [transport_apply,transport_apply,LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def groupEquiv (h : ∀ x y, L.h (f x) (f y) = H.h x y) : H.group ≃* L.group where
  toFun := transport f h
  invFun := transport f.symm (symm_preserves f h)
  left_inv := transport_inverse f h
  right_inv := transport_inverse f.symm (symm_preserves f h)
  map_mul' g k := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change f (g.val (k.val (f.symm x))) = f (g.val (f.symm (f (k.val (f.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

end Form

namespace QuaternionModel
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    (B : QuaternionModel F D) {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F}

theorem Signature.group_coordinates (sig : Signature H σ e a) (norm : B.NormTheorem)
    {m : ℕ} (dim : 3 + m = finrank D V) :
    let d := oneNegative (Units.mk0 a sig.nonzero) m
    ∃ (f : ((Fin 3 ⊕ Fin m) → D) ≃ₗ[D] V) (α : (B.hermitian d).group ≃* H.group),
      f (Pi.basisFun D _ (.inl 0)) = e ∧ (∀ x y, H.h (f x) (f y) = (B.hermitian d).h x y) ∧
      ∀ g x, (α g).val (f x) = f (g.val x) := by
  obtain ⟨f,base,eq⟩ := sig.normal_form B norm dim
  refine ⟨f,Form.groupEquiv f eq,base,eq,fun g x => ?_⟩
  change f (g.val (f.symm (f x))) = _
  rw [LinearEquiv.symm_apply_apply]

end QuaternionModel
end
end ACSP.Hermitian
