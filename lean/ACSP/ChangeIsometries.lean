import ACSP.NormAxis

/-! # Transporting isometries through a coefficient ring isomorphism -/
namespace ACSP.Hermitian
noncomputable section
variable {I R S : Type} [Fintype I] [DecidableEq I] [Ring R] [StarRing R] [Ring S] [StarRing S]
    {H : Form R (I → R)} {L : Form S (I → S)}
    (e : R ≃+* S) (h : ∀ x y, L.h (e ∘ x) (e ∘ y) = e (H.h x y))

omit [Fintype I] [DecidableEq I] in
include h in
theorem inverse_form (x y : I → S) :
    H.h (e.symm ∘ x) (e.symm ∘ y) = e.symm (L.h x y) := by
  apply e.injective
  rw [← h,RingEquiv.apply_symm_apply]
  simp [Function.comp_def]

def changeRing (h : ∀ x y, L.h (e ∘ x) (e ∘ y) = e (H.h x y)) : H.group ≃* L.group :=
  MulEquiv.ofBijective (extendGroup e.toRingHom h)
    ⟨extendGroup_injective e.toRingHom h e.injective,by
      intro g
      refine ⟨extendGroup e.symm.toRingHom (inverse_form e h) g,?_⟩
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      have eq : e.toRingHom ∘ (e.symm.toRingHom ∘ x) = x :=
        funext fun i => e.apply_symm_apply (x i)
      have t := extendGroup_point e.toRingHom (H := H) (L := L) h
        (extendGroup e.symm.toRingHom (inverse_form e h) g) (e.symm.toRingHom ∘ x)
      rw [eq] at t
      refine t.trans ?_
      have u := extendGroup_point e.symm.toRingHom (inverse_form e h) g x
      exact (congrArg (fun y => e ∘ y) u).trans (funext fun i => e.apply_symm_apply _)⟩

theorem changeRing_point (h : ∀ x y, L.h (e ∘ x) (e ∘ y) = e (H.h x y))
    (g : H.group) (x : I → R) :
    (changeRing e h g).val (e ∘ x) = e ∘ g.val x :=
  extendGroup_point e.toRingHom h _ _

namespace QuaternionModel
variable {K T : Type} [Field K] [Field T] [Algebra K R] [Algebra T S]
    (B : QuaternionModel K R) (C : QuaternionModel T S)
    (d : I → Kˣ) (a : I → Tˣ)
    (st : ∀ z, e (star z) = star (e z))
    (coeff : ∀ i, e (algebraMap K R (d i).val) = algebraMap T S (a i).val)

omit [DecidableEq I] in
include st coeff in
theorem diagonal_change (x y : I → R) :
    (C.hermitian a).h (e ∘ x) (e ∘ y) = e ((B.hermitian d).h x y) := by
  simp only [hermitian,Function.comp_apply,map_sum,map_mul,st,coeff]

theorem change_axis (i : I)
    (form : ∀ x y, (C.hermitian a).h (e ∘ x) (e ∘ y) = e ((B.hermitian d).h x y))
    (st : ∀ z, e (star z) = star (e z))
    (u : unitary R) (v : unitary S) (eq : e u.val = v.val) :
    changeRing e form (B.axis d i u) = C.axis a i v := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun S I).ext
  intro l
  have t := changeRing_point e form (B.axis d i u) (Pi.basisFun R I l)
  have b : e ∘ Pi.basisFun R I l = Pi.basisFun S I l := basis_map e.toRingHom l
  rw [b] at t
  refine t.trans ?_
  funext j
  rw [Function.comp_apply,axis_apply]
  change _ = (C.axis a i v).val (Pi.basisFun S I l) j
  rw [axis_apply,← b,Function.comp_apply]
  split <;> simp [st,eq]

end QuaternionModel
end
end ACSP.Hermitian
