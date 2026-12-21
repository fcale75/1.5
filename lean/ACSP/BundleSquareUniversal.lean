import ACSP.BundleSquareGluing

/-! # The universal property of the tensor square as a sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}

namespace SectionProduct
variable (P : SectionProduct L M) (B : SectionProduct L N)
variable (h : P.IsSquare)

def induced (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun x := (P.glue_maps B h x).choose
  map_add' := by
    intro x y
    apply P.check_local h
    intro V a t
    rw [(P.glue_maps B h (x+y)).choose_spec V a t,map_add,map_add,map_add,
      (P.glue_maps B h x).choose_spec V a t,(P.glue_maps B h y).choose_spec V a t]
  map_smul' := by
    intro c x
    apply P.check_local h
    intro V a t
    rw [(P.glue_maps B h (c • x)).choose_spec V a t,M.map_smul,N.map_smul,
      (P.glue_maps B h x).choose_spec V a t,map_smul]
    rfl

theorem induced_local (a : V ≤ U) (t : P.TrivialOn V) (x : Γ(M,U)) :
    N.presheaf.map (homOfLE a).op (P.induced B h U x) =
      P.localMap B t (M.presheaf.map (homOfLE a).op x) :=
  (P.glue_maps B h x).choose_spec V a t

theorem induced_res (a : V ≤ U) (x : Γ(M,U)) :
    P.induced B h V (M.presheaf.map (homOfLE a).op x) =
      N.presheaf.map (homOfLE a).op (P.induced B h U x) := by
  apply P.check_local h
  intro W b t
  rw [P.induced_local B h b t,restrict_twice N,restrict_twice M,P.induced_local B h _ t]

def lift : M ⟶ N :=
  show SheafOfModules.Hom M N from ⟨{
    app := fun U => ModuleCat.ofHom (P.induced B h U.unop)
    naturality := by
      intro U V i
      ext x
      exact P.induced_res B h (leOfHom i.unop) x }⟩

theorem lift_mul (x y : Γ(L,U)) : (P.lift B h).app U (P.mul U x y) = B.mul U x y := by
  change P.induced B h U (P.mul U x y) = _
  apply P.check_local h
  intro V a t
  rw [P.induced_local B h _ t,P.res,P.localMap_mul,B.res]

theorem universal (h : P.IsSquare) :
    ∃! f : M ⟶ N, ∀ (V : X.Opens) (x y : Γ(L,V)), f.app V (P.mul V x y) = B.mul V x y := by
  refine ⟨P.lift B h,fun _ => P.lift_mul B h,?_⟩
  intro f eq
  apply Scheme.Modules.hom_ext
  intro V
  ext z
  apply P.check_local h
  intro W a t
  have nat (g : M ⟶ N) : N.presheaf.map (homOfLE a).op (g.app V z) =
      g.app W (M.presheaf.map (homOfLE a).op z) :=
    (congrArg (fun m : Γ(M,V) ⟶ Γ(N,W) => m z)
      (g.mapPresheaf.naturality (homOfLE a).op)).symm
  obtain ⟨x,y,e⟩ := P.pure t (M.presheaf.map (homOfLE a).op z)
  rw [nat,nat,← e,eq,P.lift_mul]

end SectionProduct
end
end ACSP.Inversion.ProjectivePair.Cech
