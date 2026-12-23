import ACSP.LineHomSections

/-! # Restricting local homomorphisms -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineHom

def restrict (a : V ≤ U) (f : Sec M N U) : Sec M N V :=
  ⟨fun T => f.val ⟨T.val,T.property.trans a⟩,fun _ h _ b x => f.property _ (h.trans a) _ b x⟩

theorem restrict_smul (a : V ≤ U) (r : Γ(X,U)) (f : Sec M N U) :
    restrict a (r • f) = scalar a r • restrict a f := by
  apply section_ext
  intro T b
  change scalar (b.trans a) r • f.val ⟨T,b.trans a⟩ =
    scalar b (scalar a r) • f.val ⟨T,b.trans a⟩
  rw [scalar_comp]

def presheaf (M N : X.Modules) : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X,U.unop) (Sec M N U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (scalar (X := X) (leOfHom i.unop))).obj
      (ModuleCat.of Γ(X,V.unop) (Sec M N V.unop))) {
    toFun := fun f => restrict (leOfHom i.unop) f
    map_add' := fun _ _ => rfl
    map_smul' := fun r f => restrict_smul (leOfHom i.unop) r f }
  map_id U := by
    rfl
  map_comp i j := by
    rfl

theorem restrict_apply (a : V ≤ U) (f : Sec M N U) (b : T ≤ V) (x : Γ(M,T)) :
    (restrict a f).val ⟨T,b⟩ x = f.val ⟨T,b.trans a⟩ x := rfl

theorem restrict_compatible (a : V ≤ U) (f : Sec M N U) (b : T ≤ V) (x : Γ(M,V)) :
    LocalFrameMap.res N b (f.val ⟨V,a⟩ x) = f.val ⟨T,b.trans a⟩ (LocalFrameMap.res M b x) :=
  f.property _ a _ b x

end LineHom
end
end ACSP.Inversion.ProjectivePair.Cech
