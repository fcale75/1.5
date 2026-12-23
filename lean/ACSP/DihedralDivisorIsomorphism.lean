import ACSP.DihedralLocalDivisor

/-! # Multiplication identifies the functions with sections vanishing on the divisor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z W : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {U : X.Opens} {j : Y ⟶ X} {f : Z ⟶ X} {g : W ⟶ Z}
namespace SectionDivisor
open CategoryTheory.Limits hiding pullback
variable {s : Γ(L,⊤)} {e : Γ(L,U)} {a : Γ(X,U)}
    (cut : CutsOut s j) (i : (pullback j).obj L ≅ M)

theorem kernel_app_injective (U : X.Opens) :
    Function.Injective ((kernel.ι (alongSection i)).app U) := by
  let F := Scheme.Modules.toPresheaf X
  have mono := (NatTrans.mono_iff_mono_app (F.map (kernel.ι (alongSection i)))).mp
    (F.map_mono _) (.op U)
  exact (AddCommGrpCat.mono_iff_injective _).mp mono

theorem onto_kernel (h : IsAffineOpen U) (frame : LocalFrameMap.FrameOn L U e) :
    Function.Surjective ((toKernel cut i).app U) := by
  intro x
  obtain ⟨a,ha⟩ := (DeckValue.gen frame).2 (LocalFrameMap.res L le_top s)
  obtain ⟨b,hb⟩ := (DeckValue.gen frame).2 ((kernel.ι (alongSection i)).app U x)
  have hv : (alongSection i).app U (b • e) = 0 := by
    change b • e = _ at hb
    rw [hb]
    change (kernel.ι (alongSection i) ≫ alongSection i).app U x = 0
    rw [kernel.condition]
    rfl
  change a • e = _ at ha
  obtain ⟨c,rfl⟩ := kernel_dvd h cut frame (a := a) ha.symm i hv
  refine ⟨c,kernel_app_injective i U ?_⟩
  rw [kernel_value,← ha,← mul_smul,mul_comm]
  exact hb

theorem injective_kernel [AlgebraicGeometry.IsIntegral X] (nd : ¬ IsDominant j)
    (h : IsAffineOpen U) (frame : LocalFrameMap.FrameOn L U e) :
    Function.Injective ((toKernel cut i).app U) := by
  by_cases hu : Nonempty U
  · obtain ⟨a,ha⟩ := (DeckValue.gen frame).2 (LocalFrameMap.res L le_top s)
    have nz := regular cut h nd (e := e) (a := a) ha.symm
    intro (x : Γ(X,U)) (y : Γ(X,U)) eq
    have eq' := congrArg ((kernel.ι (alongSection i)).app U) eq
    change a • e = _ at ha
    rw [kernel_value,kernel_value,← ha,← mul_smul,← mul_smul] at eq'
    have t : x * a = y * a := (DeckValue.gen frame).1 eq'
    have r : x = y := mul_right_cancel₀ nz t
    exact r
  have emp : U = ⊥ := by
    apply le_bot_iff.mp
    intro z hz
    exact (hu ⟨z,hz⟩).elim
  subst U
  exact fun x y _ => (PointImage.bottom (functions X)).elim x y

def kernelIso [AlgebraicGeometry.IsIntegral X] (free : locallyFreeOne L)
    (nd : ¬ IsDominant j) : functions X ≅ kernel (alongSection i) := by
  have : IsIso (toKernel cut i) := iso_on_frames free _ fun _ h _ frame =>
    ⟨injective_kernel cut i nd h frame,onto_kernel cut i h frame⟩
  exact asIso (toKernel cut i)

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
