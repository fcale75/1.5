import ACSP.CechSectionQuotient

/-! # First cohomology of a direct image

Use the same resolution on the source and after applying direct image.
Only on the source do we need to lift quotient sections on the opens.
No condition on the fibers of the morphism is used.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o)
    {Y : Scheme.{0}} {u : Y} {t : Y ⟶ Y} (E : Atlas Y t u)
    (π : Y ⟶ X) (S : ShortComplex Y.Modules)

set_option maxHeartbeats 800000

def globalPush (N : Y.Modules) :
    Sections p ((Scheme.Modules.pushforward π).obj N) ⊤ ≃ₗ[k] Sections (π ≫ p) N ⊤ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change π.appTop (scalars p ⊤ a) • (show Γ(N,⊤) from x) =
      scalars (π ≫ p) ⊤ a • (show Γ(N,⊤) from x)
    have eq : π.appTop (scalars p ⊤ a) = scalars (π ≫ p) ⊤ a := by
      let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      have t : X.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op ≫ π.appTop =
          π.appTop ≫ Y.presheaf.map (homOfLE le_top).op :=
        π.naturality (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op
      have h : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op) ≫ π.appTop =
          b ≫ (π ≫ p).appTop ≫ Y.presheaf.map (homOfLE le_top).op := by
        rw [Category.assoc,Category.assoc,t,Scheme.Hom.comp_appTop,Category.assoc]
      exact congrArg (fun f : CommRingCat.of k ⟶ Γ(Y,⊤) => f.hom a) h
    rw [eq]

def pushQuotient :
    sectionQuotient p (S.map (Scheme.Modules.pushforward π)) ≃ₗ[k]
      sectionQuotient (π ≫ p) S := by
  refine Submodule.Quotient.equiv _ _ (globalPush p π S.X₃) ?_
  ext z
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨globalPush p π S.X₂ w,rfl⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,⟨(globalPush p π S.X₂).symm w,rfl⟩,rfl⟩

variable [CharP k 2]

theorem compare_upstairs [TopCat.Presheaf.IsFlasque S.X₂.presheaf] [Mono S.f]
    (ex : S.ShortExact) (localVan : affineAcyclic S.X₁) :
    Function.Bijective (sectionComparison (π ≫ p) E S) := by
  refine ⟨sectionComparison_injective _ _ _ ex.exact,sectionComparison_onto _ _ _ ex.exact ?_⟩
  intro J
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp J.property.2
  have h : region E J.val = E.U i := by
    rw [hi]
    apply le_antisymm (iInf_le (fun j : ({i} : Finset Y) => E.U j.val) ⟨i,by simp⟩)
    refine le_iInf fun j => ?_
    rw [Finset.mem_singleton.mp j.property]
  exact onto_affine ex localVan _ (h.symm ▸ E.affine i)

open CategoryTheory.Limits

/-- Compare the two covers via the cokernel of L → I for an injective I. -/
def firstEdge (L : Y.Modules) (localVan : affineAcyclic L) :
    {e : firstCohomology p D ((Scheme.Modules.pushforward π).obj L) →ₗ[k]
      firstCohomology (π ≫ p) E L // Function.Injective e} := by
  let R := ShortComplex.mk _ _ (cokernel.condition (Injective.ι L))
  have ex : R.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι L)) }
  have := ex.mono_f
  have : TopCat.Presheaf.IsFlasque R.X₂.presheaf :=
    injective_module_flasque (Injective.under L)
  let H := Scheme.Modules.pushforward π
  let A := R.map H
  have : Mono A.f := H.map_mono R.f
  have : TopCat.Presheaf.IsFlasque A.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf π.base
  let e := LinearEquiv.ofBijective (sectionComparison (π ≫ p) E R)
    (compare_upstairs p E π R ex localVan)
  let q := (pushQuotient p π R).trans e.symm
  refine ⟨q.toLinearMap.comp (sectionComparison p D A),q.injective.comp ?_⟩
  exact sectionComparison_injective p D A
    (ex.exact.map_of_mono_of_preservesKernel H inferInstance inferInstance)

end
end ACSP.Inversion.ProjectivePair.Cech

