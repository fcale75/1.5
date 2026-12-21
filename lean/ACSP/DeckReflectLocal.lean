import ACSP.DeckLineBundle
import ACSP.DeckSectionUnique
import ACSP.LineFrameNear
import ACSP.SquareProduct

/-! # Reflecting a frame through a finite étale translation cover -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {M : X.Modules} {U : X.Opens}
    {f : Y ⟶ X} {G : Type} [Group G]
set_option maxHeartbeats 1700000

theorem frame_of_multiple {e t : Γ(M,U)} (fr : FrameOn M U e)
    {a : Γ(X,U)} (ha : a • t = e) : FrameOn M U t := by
  obtain ⟨b,hb⟩ := (DeckValue.gen fr).2 t
  change b • e = t at hb
  have unit : IsUnit b := by
    apply IsUnit.of_mul_eq_one a
    apply (DeckValue.gen fr).1
    change (b*a) • e = (1 : Γ(X,U)) • e
    rw [mul_comm,mul_smul,hb,ha,one_smul]
  rw [← hb]
  intro V h
  unfold res
  rw [M.map_smul]
  exact TensorFrame.scale_unit (fr V h) (unit.map _)

theorem onFunctions.frame (A : LineAction f M G) (aff : IsAffineOpen U)
    {e t : Γ(M,U)} (fr : FrameOn M U e)
    (basis : TensorFrame.Generator Γ(Y,f ⁻¹ᵁ U) (pullSection f M U t)) :
    FrameOn M U t := by
  let _ := (f.app U).hom.toAlgebra
  have inj := (A.affine U aff).injective fr
  obtain ⟨flat,σ,graphs,ig,formula,semilinear⟩ := A.affine U aff
  obtain ⟨a,ha⟩ := basis.2 (pullSection f M U e)
  change a • pullSection f M U t = pullSection f M U e at ha
  have fixed (g : G) (r : Γ(M,U)) :
      (A.act g).app U (pullSection f M U r) = pullSection f M U r :=
    congrArg (fun j : M ⟶ directImage M f => j.app U r) (A.fixed g)
  have inv (g : G) : σ g a = a := by
    apply basis.1
    have eq := semilinear g a (pullSection f M U t)
    rw [ha,fixed,fixed] at eq
    exact eq.symm.trans ha.symm
  obtain ⟨b,hb⟩ := function_descent σ graphs ig formula inv
  apply frame_of_multiple fr (a := b)
  apply inj
  change pullSection f M U (b • t) = pullSection f M U e
  rw [pull_smul,show f.app U b = a from hb,ha]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
