import ACSP.DihedralTensorKernel

/-! # Restriction of any line bundle to the divisor of a section -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
open CategoryTheory.Limits hiding pullback
noncomputable section
set_option maxHeartbeats 2000000
variable {X Y : Scheme.{0}} {j : Y ⟶ X} {K N L : X.Modules} {M : Y.Modules}
    {U : X.Opens}
namespace SectionDivisor
variable (T : TensorPairing K N L) {s : Γ(N,⊤)}
    (cut : CutsOut s j) (i : (pullback j).obj L ≅ M)
variable (n : locallyFreeOne N)

def twistedKernel [AlgebraicGeometry.IsIntegral X] (nd : ¬ IsDominant j)
    (k : locallyFreeOne K) : K ≅ kernel (alongSection i) := by
  suffices IsIso (intoKernel T cut i n) from asIso (intoKernel T cut i n)
  apply iso_common_frames k n
  intro V v e he u hu
  obtain ⟨a,ha⟩ := (DeckValue.gen hu).2 (LocalFrameMap.res N le_top s)
  have fr := PointFrames.product_frame T he hu
  have val := kernel_formula T cut i n (a := a) (u := u) ha.symm e
  constructor
  · by_cases hv : Nonempty V
    · have nz := regular cut v nd (e := u) (a := a) ha.symm
      intro x y
      obtain ⟨b,rfl⟩ := (DeckValue.gen he).2 x
      obtain ⟨c,rfl⟩ := (DeckValue.gen he).2 y
      intro h
      have q := (val b).symm.trans
        ((congrArg ((kernel.ι (alongSection i)).app V) h).trans (val c))
      have eq : b = c := mul_right_cancel₀ nz ((DeckValue.gen fr).1 q)
      rw [eq]
    have emp : V = ⊥ := by
      apply le_bot_iff.mp
      intro z hz
      exact (hv ⟨z,hz⟩).elim
    subst V
    exact fun x y _ => (PointImage.bottom K).elim x y
  intro x
  obtain ⟨b,hb⟩ := (DeckValue.gen fr).2 ((kernel.ι (alongSection i)).app V x)
  have z : (alongSection i).app V (b • T.mul V e u) = 0 := by
    change b • T.mul V e u = _ at hb
    rw [hb]
    change (kernel.ι (alongSection i) ≫ alongSection i).app V x = 0
    rw [kernel.condition]
    rfl
  have zero : j.app V b = 0 := by
    apply (DeckValue.gen (alongSection_frame i fr)).1
    let y : Γ(M,j ⁻¹ᵁ V) := (alongSection i).app V (T.mul V e u)
    change j.app V b • y = (0 : Γ(Y,j ⁻¹ᵁ V)) • y
    rw [zero_smul]
    exact ((alongSection i).app_smul _ _).symm.trans z
  obtain ⟨c,rfl⟩ := equation_dvd v cut (a := a) (e := u) ha.symm zero
  exact ⟨c • e,kernel_app_injective i V ((val c).trans (by rw [mul_comm]; exact hb))⟩

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
