import ACSP.DihedralCommonFrames

/-! # Tensoring with the section of the divisor -/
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

theorem restriction_epi [IsClosedImmersion j] (line : locallyFreeOne L) :
    Epi (alongSection i) := by
  constructor
  intro B f g h
  apply affine_frame_ext line
  intro V v e he x
  obtain ⟨b,hb⟩ := (DeckValue.gen (alongSection_frame i he)).2 x
  obtain ⟨a,rfl⟩ := j.app_surjective V v b
  have eq : (alongSection i).app V (a • e) = x := ((alongSection i).app_smul a e).trans hb
  rw [← eq]
  exact congrArg (fun u : L ⟶ B => u.app V (a • e)) h

def times (s : Γ(N,⊤)) : K ⟶ L :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom ((T.mul V.unop).flip (LocalFrameMap.res N le_top s))
    naturality := by
      intro V W u
      ext x
      have a := T.natural (leOfHom u.unop) x (LocalFrameMap.res N le_top s)
      unfold LocalFrameMap.res at a
      rw [SectionProduct.restrict_twice] at a
      exact a }⟩

theorem times_formula {u : Γ(N,U)} {a : Γ(X,U)}
    (eq : LocalFrameMap.res N (le_top : U ≤ ⊤) s = a • u)
    (e : Γ(K,U)) (b : Γ(X,U)) :
    (times T s).app U (b • e) = (b*a) • T.mul U e u := by
  change T.mul U (b • e) (LocalFrameMap.res N le_top s) = _
  rw [eq,_root_.map_smul (T.mul U),LinearMap.smul_apply,_root_.map_smul,mul_smul]

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
