import ACSP.DihedralOrthogonalProjection

/-! # Disjointness tested on rational vectors -/
namespace ACSP.Hermitian.Trace
open Module Isotropic QuaternionModel
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {H : Form E V}
variable {F : Type} [Field F] [CharZero F] [Algebra F E] (B : QuaternionModel F E)
    {σ : F →+* ℝ} {L L₀ L₁ : Submodule E V} {u : V} {a : F}
local notation "ι" => algebraMap F E

def PositiveOn (H : Form E V) (σ : F →+* ℝ) (L : Submodule E V) : Prop :=
  ∀ x ∈ L, x ≠ 0 → ∀ c : F, H.h x x = ι c → 0 < σ c

def Separated (H : Form E V) (σ : F →+* ℝ) (L₀ L₁ : Submodule E V) : Prop :=
  ∀ z, Perp H L₀ z → Perp H L₁ z → ∀ c : F, H.h z z = ι c → 0 ≤ σ c

omit [CharZero F] in
theorem PositiveOn.anisotropic (h : PositiveOn H σ L) :
    ∀ x ∈ L, H.h x x = 0 → x = 0 := by
  intro x hx e
  by_contra n
  have t := h x hx n 0 (e.trans (map_zero _).symm)
  rw [map_zero] at t
  exact lt_irrefl _ t

omit [CharZero F] in
theorem PositiveOn.nonneg (h : PositiveOn H σ L)
    {x : V} (hx : x ∈ L) {c : F} (e : H.h x x = ι c) : 0 ≤ σ c := by
  by_cases n : x = 0
  · rw [n,zero_left] at e
    rw [(ι).injective (e.symm.trans (map_zero _).symm),map_zero]
  exact (h _ hx n _ e).le

omit [CharZero F] in
theorem pythagoras {x y : V} (orth : H.h x y = 0)
    {a b : F} (hx : H.h x x = ι a) (hy : H.h y y = ι b) :
    H.h (x+y) (x+y) = ι (a+b) := by
  rw [H.add,H.add_right,H.add_right,H.symm x y,orth,star_zero,zero_add,add_zero,
    hx,hy,map_add]

include B in
theorem Separated.sum_not_positive [FiniteDimensional E V]
    (sig : Signature H σ u a) (sep : Separated H σ L₀ L₁) :
    ¬ PositiveOn H σ (L₀ ⊔ L₁) := by
  intro h
  obtain ⟨y,hy,p⟩ := project H _ h.anisotropic u
  obtain ⟨c,hc⟩ := B.fixed (H.symm y y).symm
  obtain ⟨d,hd⟩ := B.fixed (H.symm (u-y) (u-y)).symm
  have pos := h.nonneg hy hc.symm
  have nonneg := sep (u-y) (fun z hz => p _ (Submodule.mem_sup_left hz))
    (fun z hz => p _ (Submodule.mem_sup_right hz)) d hd.symm
  have e := pythagoras (p y hy) hd.symm hc.symm
  rw [sub_add_cancel,sig.1] at e
  have neg := sig.2.1
  rw [(ι).injective e,map_add] at neg
  exact (not_lt_of_ge (add_nonneg nonneg pos)) neg

end
end ACSP.Hermitian.Trace
