import ACSP.DihedralPositiveSubspace

/-! # A nonpositive direction after projection onto the second positive subspace -/
namespace ACSP.Hermitian.Trace
open Module Isotropic QuaternionModel
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {H : Form E V}
variable {F : Type} [Field F] [CharZero F] [Algebra F E] (B : QuaternionModel F E)
    {σ : F →+* ℝ} {L L₀ L₁ : Submodule E V} {u : V} {a : F}
local notation "ι" => algebraMap F E

include B in
theorem projected_nonpositive [FiniteDimensional E V]
    (sig : Signature H σ u a) (pos : PositiveOn H σ L₁)
    (sep : Separated H σ L₀ L₁) :
    ∃ x ∈ L₀, ∃ y ∈ L₁, x ≠ y ∧ Perp H L₁ (x-y) ∧
      ∃ d : F, H.h (x-y) (x-y) = ι d ∧ σ d ≤ 0 := by
  have bad := sep.sum_not_positive B sig
  unfold PositiveOn at bad
  push Not at bad
  obtain ⟨w,hw,nw,c,wc,le⟩ := bad
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨y,hy,p⟩ := project H L₁ pos.anisotropic x
  have ne : x ≠ y := by
    intro eq
    exact (not_lt_of_ge le) (pos _ (L₁.add_mem (eq.symm ▸ hy) hz) nw _ wc)
  obtain ⟨d,hd⟩ := B.fixed (H.symm (x-y) (x-y)).symm
  obtain ⟨b,hb⟩ := B.fixed (H.symm (y+z) (y+z)).symm
  have yz := L₁.add_mem hy hz
  have nonneg := pos.nonneg yz hb.symm
  have e := pythagoras (p _ yz) hd.symm hb.symm
  rw [← add_assoc,sub_add_cancel,wc] at e
  rw [(ι).injective e,map_add] at le
  exact ⟨x,hx,y,hy,ne,p,d,hd.symm,by linarith⟩

end
end ACSP.Hermitian.Trace
