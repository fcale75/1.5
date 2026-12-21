import ACSP.CancelLineGlue

/-! # An isomorphism after cancelling an invertible sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N B L : X.Modules} {U V W : X.Opens}
    (T : TensorPairing M B L) (S : TensorPairing N B L)
set_option maxHeartbeats 1200000

variable (line : locallyFreeOne B)

def cancelMap (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun x := (T.glue_agrees S line x).choose
  map_add' := by
    intro x y
    apply (T.glue_agrees S line (x+y)).choose_spec.unique T S line
    intro V i t
    rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      (T.glue_agrees S line x).choose_spec V i t,(T.glue_agrees S line y).choose_spec V i t]
  map_smul' := by
    intro a x
    apply (T.glue_agrees S line (a • x)).choose_spec.unique T S line
    intro V i t
    unfold LocalFrameMap.res
    rw [M.map_smul,N.map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
    exact congrArg (fun z => _ • z) ((T.glue_agrees S line x).choose_spec V i t)

theorem cancel_agrees (x : Γ(M,U)) : T.agrees S x (T.cancelMap S line U x) :=
  (T.glue_agrees S line x).choose_spec

theorem cancelMap_res (i : V ≤ U) (x : Γ(M,U)) :
    T.cancelMap S line V (LocalFrameMap.res M i x) =
      LocalFrameMap.res N i (T.cancelMap S line U x) :=
  (T.cancel_agrees S line _).unique T S line ((T.cancel_agrees S line x).restrict T S i)

def cancelHom : M ⟶ N :=
  show SheafOfModules.Hom M N from ⟨{
    app := fun U => ModuleCat.ofHom (T.cancelMap S line U.unop)
    naturality := by
      intro U V i
      ext x
      exact T.cancelMap_res S line (leOfHom i.unop) x }⟩

theorem cancel_id : T.cancelHom S line ≫ S.cancelHom T line = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change S.cancelMap T line U (T.cancelMap S line U x) = x
  apply (S.cancel_agrees T line _).unique S T line
  exact fun V i t => (T.cancel_agrees S line x V i t).symm

def cancelRight : M ≅ N :=
  ⟨T.cancelHom S line,S.cancelHom T line,T.cancel_id S line,S.cancel_id T line⟩

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
