import ACSP.DihedralOrthogonalSpace

/-! # When the common perpendicular contains a negative vector -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

variable {L J : Submodule E V} (defi : B.definite) (sig : Signature H σ u a)

include defi sig in
theorem positive_sum (meet : ¬ Separated H σ L J) : PositiveOn H σ (L ⊔ J) := by
  unfold Separated at meet
  push Not at meet
  obtain ⟨v,p,q,b,vv,neg⟩ := meet
  have s := change_axis B defi sig vv neg
  intro x hx nx
  apply s.2.2.1 x nx
  rw [H.symm,perp_sum.mpr ⟨p,q⟩ x hx,star_zero]

variable [CharZero F] [FiniteDimensional E V]

include sig B in
theorem negative_perp (h : PositiveOn H σ L) :
    ∃ (v : V) (b : F), Perp H L v ∧ H.h v v = ι b ∧ σ b < 0 := by
  obtain ⟨y,hy,p⟩ := project H _ h.anisotropic u
  obtain ⟨c,hc⟩ := B.fixed (H.symm y y).symm
  obtain ⟨d,hd⟩ := B.fixed (H.symm (u-y) (u-y)).symm
  refine ⟨_,d,p,hd.symm,?_⟩
  have e := pythagoras (p y hy) hd.symm hc.symm
  rw [sub_add_cancel,sig.1] at e
  have neg := sig.2.1
  rw [(ι).injective e,map_add] at neg
  exact lt_of_le_of_lt (le_add_of_nonneg_right (h.nonneg hy hc.symm)) neg

include defi sig in
theorem perpendicular_signature (h : PositiveOn H σ L) :
    finrank E L + finrank E (orthogonal H L) = finrank E V ∧
    ∃ v b, Signature (onSpace H (orthogonal H L)) σ v b := by
  obtain ⟨v,b,p,vv,neg⟩ := negative_perp B sig h
  exact ⟨Submodule.finrank_add_eq_of_isCompl h.complement,_ ,b,
    onSpace_signature (change_axis B defi sig vv neg) (L := orthogonal H L) p⟩

include sig defi in
theorem meeting_iff : ¬ Separated H σ L J ↔ PositiveOn H σ (L ⊔ J) := by
  refine ⟨positive_sum B defi sig,?_⟩
  intro pos sep
  exact Separated.sum_not_positive B sig sep pos

end
end ACSP.Hermitian.Trace
