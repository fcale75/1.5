import ACSP.CoverComplexDegreeZero
import ACSP.CechLeftExact

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) {M N : X.Modules}

open CategoryTheory.Limits

def act (f : M ⟶ N) : family p W M →ₗ[k] family p W N where
  toFun x J := onSections p f (patch W J) (x J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun J => map_smul (onSections p f (patch W J)) c (x J)

theorem commute (f : M ⟶ N) (x : family p W M) :
    diff p W N (act p W f x) = act p W f (diff p W M x) := by
  funext J
  simp only [act,diff,entry,LinearMap.coe_mk,AddHom.coe_mk,map_sum,onSections_restrict]

omit [DecidableEq ι] in
theorem act_aug (f : M ⟶ N) (x : Sections p M ⊤) :
    act p W f (aug p W M x) = aug p W N (onSections p f ⊤ x) := by
  funext J
  by_cases e : J.card = 1
  · change onSections p f _ (aug p W M x J) = _
    rw [aug_apply p W M _ _ e,aug_apply p W N _ _ e,onSections_restrict]
  · change onSections p f _ (aug p W M x J) = _
    rw [aug_faces p W M x J e,aug_faces p W N _ J e,map_zero]

omit [DecidableEq ι] in
theorem act_faces (f : M ⟶ N) {n : ℕ} {x : family p W M} (h : x ∈ faces p W M n) :
    act p W f x ∈ faces p W N n := by
  intro J e
  change onSections p f _ (x J) = 0
  rw [h J e,map_zero]

omit [DecidableEq ι] in
theorem act_inj (f : M ⟶ N) [Mono f] : Function.Injective (act p W f) := by
  intro x y h
  funext J
  have m := (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf X).map f)).mp
    ((Scheme.Modules.toPresheaf X).map_mono f) (.op (patch W J))
  exact (AddCommGrpCat.mono_iff_injective _).mp m (congrFun h J)

omit [DecidableEq ι] in
theorem reflect (f : M ⟶ N) [Mono f] {n : ℕ} {x : family p W M}
    (h : act p W f x ∈ faces p W N n) : x ∈ faces p W M n := by
  intro J e
  have m := (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf X).map f)).mp
    ((Scheme.Modules.toPresheaf X).map_mono f) (.op (patch W J))
  apply (AddCommGrpCat.mono_iff_injective _).mp m
  exact (h J e).trans (map_zero (onSections p f (patch W J))).symm

end
end ACSP.Polarization.Finiteness.CoverComplex
