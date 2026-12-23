import ACSP.FlatFrameSections

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


theorem flat_factor (sq : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (free : locallyFreeOne M) (t : N ⟶ directImage M f)
    (eq : t ≫ viaMap (rfl : p ≫ f = p ≫ f) M = t ≫ viaMap sq.w.symm M) :
    ∃ j : N ⟶ M, j ≫ pull f M = t := by
  have lift (V : X.Opens) (x : Γ(N,V)) : ∃ y, (pull f M).app V y = t.app V x := by
    apply flat_sections sq free
    exact congrArg (fun d : N ⟶ directImage M (p ≫ f) => d.app V x) eq
  choose a ha using lift
  let b (V : X.Opens) : Γ(N,V) →ₗ[Γ(X,V)] Γ(M,V) :=
    { toFun := a V
      map_add' := by
        intro x y
        apply flat_injective f free
        rw [map_add,ha,ha,ha,map_add]
      map_smul' := by
        intro c x
        apply flat_injective f free
        rw [ha,Hom.app_smul,Hom.app_smul,ha]
        rfl }
  let j : N ⟶ M := show SheafOfModules.Hom N M from ⟨{
    app := fun V => ModuleCat.ofHom (b V.unop)
    naturality := by
      intro V W i
      ext x
      let u := leOfHom i.unop
      change a W.unop (res N u x) = res M u (a V.unop x)
      apply flat_injective f free
      exact (ha _ _).trans ((LocalFrameMap.naturality t u x).trans
        ((congrArg (res (directImage M f) u) (ha V.unop x).symm).trans
          (LocalFrameMap.naturality (pull f M) u _).symm)) }⟩
  refine ⟨j,?_⟩
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  exact ha V x

theorem flat_faithful (f : Y ⟶ X) [IsAffineHom f] [Flat f] [Surjective f]
    (free : locallyFreeOne M) {j k : N ⟶ M}
    (eq : (pullback f).map j = (pullback f).map k) : j = k := by
  have a : j ≫ pull f M = k ≫ pull f M := by
    have w := (pullbackPushforwardAdjunction f).unit.naturality j
    have v := (pullbackPushforwardAdjunction f).unit.naturality k
    rw [Functor.comp_map,eq] at w
    exact w.trans v.symm
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  apply flat_injective f free
  exact congrArg (fun d : N ⟶ directImage M f => d.app V x) a

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
