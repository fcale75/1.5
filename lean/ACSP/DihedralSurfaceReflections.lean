import ACSP.DihedralFramePlane

/-! # In these coordinates the fixed points are 0 and 1 -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
open scoped Matrix.Module

open Arithmetic.Dihedral Inversion
variable [CharZero Dᵐᵒᵖ]
variable {k M Z N R : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup Z]
    [Module k Z] [AddCommGroup N] [Module k N] [Group R]
    {L : Evaluation k M Z} {S : Evaluation k N k} (B : Action L R)
    (C : SurfaceCoordinates L S) (Q : SquarePullback k)
    (e : B.Δ →* A.levelTwo ι)


theorem two_fixed_points [NeZero (2 : k)] (T : Type) [AddCommGroup T] [Module O T]
    (natural : ∀ g a b, A.surfaceRows ι T (e g) a b →
      Nonempty (C.Natural Q (B.middle g) a b))
    {s u : B.Δ} (hs : e s = A.reflection ι) (hu : e u = A.shear ι) :
    ∃ φ : B.Δ →* Aff k, (∃ z : Z, z ≠ 0 ∧ ∀ g, lin (φ g) • B.classes g z = z) ∧
      (∀ t : k, shift (φ s) + lin (φ s)*t = t ↔ t = 0) ∧
      (∀ t : k, shift (φ (u*s)) + lin (φ (u*s))*t = t ↔ t = 1) := by
  let p := A.surfacePlane ι B C Q e T natural hs hu
  refine ⟨p.affine,⟨L.π p.w,p.nonzero,?_⟩,?_,?_⟩
  · intro g
    rw [p.lin_affine,p.character,inv_smul_smul₀ (p.coeff_ne g)]
  · intro t
    rw [p.first.1,p.first.2,neg_one_mul,zero_add,neg_eq_iff_add_eq_zero,← two_mul]
    exact mul_eq_zero.trans (or_iff_right (NeZero.ne _))
  · intro t
    rw [p.second.1,p.second.2,neg_one_mul,← sub_eq_add_neg]
    change (2 : k) - t = t ↔ _
    rw [sub_eq_iff_eq_add,← two_mul]
    exact ⟨fun h => mul_left_cancel₀ (NeZero.ne (2 : k)) (h.symm.trans (mul_one _).symm),
      fun h => by rw [h,mul_one]⟩

end
end ACSP.Hermitian.Form.UnitPair.Frame
