import Mathlib.AlgebraicGeometry.Modules.Sheaf
import ACSP.InversionGeometricComplex

/-! # Restricting sections to intersections in a finite cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    (D : Atlas X s o)

def scalars (U : X.Opens) : k →+* Γ(X,U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

abbrev Sections (_p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules) (U : X.Opens) :=
  Γ(M,U)

instance module (U : X.Opens) : Module k (Sections p M U) :=
  Module.compHom Γ(M,U) (scalars p U)

theorem scalar_res {U V : X.Opens} (h : V ≤ U) (a : k) :
    X.presheaf.map (homOfLE h).op (scalars p U a) = scalars p V a := by
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop
  change X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE le_top).op (b.hom a)) =
    X.presheaf.map (homOfLE le_top).op (b.hom a)
  rw [← Functor.map_comp_apply]
  rfl

def restrict {U V : X.Opens} (h : V ≤ U) : Sections p M U →ₗ[k] Sections p M V where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' a x := by
    change M.presheaf.map (homOfLE h).op (scalars p U a • x) =
      scalars p V a • M.presheaf.map (homOfLE h).op x
    rw [M.map_smul,scalar_res]

theorem restrict_trans {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V)
    (x : Sections p M U) :
    restrict p M g (restrict p M h x) = restrict p M (g.trans h) x := by
  change M.presheaf.map (homOfLE g).op (M.presheaf.map (homOfLE h).op x) =
    M.presheaf.map (homOfLE (g.trans h)).op x
  rw [← Functor.map_comp_apply]
  rfl

def region (J : Finset X) : X.Opens := ⨅ i : J, D.U i.val

theorem region_anti {J K : Finset X} (h : J ⊆ K) : region D K ≤ region D J :=
  le_iInf fun i => iInf_le (fun j : K => D.U j.val) ⟨i.val,h i.property⟩

abbrev term (J : Finset X) := Sections p M (region D J)

def res {J K : Finset X} (h : J ⊆ K) : term p M D J →ₗ[k] term p M D K :=
  restrict p M (region_anti D h)

theorem res_trans {J K L : Finset X} (h : J ⊆ K) (g : K ⊆ L)
    (x : term p M D J) :
    res p M D g (res p M D h x) = res p M D (h.trans g) x :=
  restrict_trans _ _ _ _ _

end
end ACSP.Inversion.ProjectivePair.Cech
