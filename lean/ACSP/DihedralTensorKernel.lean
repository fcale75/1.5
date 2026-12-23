import ACSP.DihedralTensorSection

/-! # The section times any other section restricts to zero -/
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

include cut in
theorem equation_zero {u : Γ(N,U)} {a : Γ(X,U)} (hu : LocalFrameMap.FrameOn N U u)
    (eq : LocalFrameMap.res N (le_top : U ≤ ⊤) s = a • u) :
    j.app U a = 0 := by
  have hz : (LocalFrameMap.pull j N).app ⊤ s = 0 :=
    (cut _ _).mpr ⟨𝟙 _,Category.id_comp _⟩
  have v := LocalFrameMap.naturality (LocalFrameMap.pull j N) (le_top : U ≤ ⊤) s
  rw [eq,hz,map_zero] at v
  apply (DeckValue.gen (inverseImage_frame j hu)).1
  change j.app U a • LocalFrameMap.pullSection j N U u =
    (0 : Γ(Y,j ⁻¹ᵁ U)) • LocalFrameMap.pullSection j N U u
  rw [zero_smul,← LocalFrameMap.pull_smul]
  exact v

include cut n in
theorem times_zero : times T s ≫ alongSection i = 0 := by
  apply affine_frame_ext n
  intro V _ u hu e
  obtain ⟨a,ha⟩ := (DeckValue.gen hu).2 (LocalFrameMap.res N le_top s)
  have hz := equation_zero cut hu (a := a) ha.symm
  change (alongSection i).app V (T.mul V e (LocalFrameMap.res N le_top s)) = 0
  change a • u = _ at ha
  rw [← ha,_root_.map_smul]
  exact ((alongSection i).app_smul a (T.mul V e u)).trans
    ((congrArg (fun r : Γ(Y,j ⁻¹ᵁ V) => r •
      (show Γ(M,j ⁻¹ᵁ V) from (alongSection i).app V (T.mul V e u))) hz).trans (zero_smul _ _))

def intoKernel : K ⟶ kernel (alongSection i) :=
  kernel.lift _ (times T s) (times_zero T cut i n)

theorem kernel_formula {u : Γ(N,U)} {a : Γ(X,U)}
    (eq : LocalFrameMap.res N (le_top : U ≤ ⊤) s = a • u)
    (e : Γ(K,U)) (b : Γ(X,U)) :
    (kernel.ι (alongSection i)).app U ((intoKernel T cut i n).app U (b • e)) =
      (b*a) • T.mul U e u := by
  change (intoKernel T cut i n ≫ kernel.ι (alongSection i)).app U _ = _
  rw [intoKernel,kernel.lift_ι]
  exact times_formula T eq e b

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
