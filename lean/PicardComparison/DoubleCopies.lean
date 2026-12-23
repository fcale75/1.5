import DoubleProjection
import Copies
import ACSP.AffineFrameIso

/-! # Pulling back and pushing forward a line along a double cover

If the quotient of the direct image of functions by constants is trivial,
the same construction on each line gives a self-extension of that line.
-/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapBasisExtension
noncomputable section
set_option maxHeartbeats 2800000
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {L : X.Modules} {U V : X.Opens}

theorem times_unit (e : Γ(L,U)) (a : Γ(X,U)) :
    times f e ((unitMap f).app U a) = (pull f L).app U (a • e) :=
  (LocalFrameMap.pull_smul f a e).symm

variable [AlgebraicGeometry.IsReduced X] [Surjective f] [QuasiCompact f]
    (i : quotient f ≅ functions X) (free : locallyFreeOne L)

abbrev form (i : quotient f ≅ functions X) : direct f ⟶ functions X :=
  (seq f).g ≫ i.hom

theorem form_exact (i : quotient f ≅ functions X) (U : X.Opens) :
    Function.Exact ((unitMap f).app U) ((form f i).app U) := by
  have se := short f
  have := se.mono_f
  have ex := se.exact.map_of_mono_of_preservesKernel (Scheme.Modules.toPresheaf X)
    inferInstance inferInstance
  intro y
  constructor
  · intro h
    have z : (seq f).g.app U y = 0 :=
      Snapper.mono_sections i.hom U (h.trans (map_zero (i.hom.app U).hom).symm)
    exact TopCat.Presheaf.sections_exact_of_exact (U := U) ex (s := y) z
  · rintro ⟨a,rfl⟩
    change ((seq f).f ≫ (seq f).g ≫ i.hom).app U a = 0
    rw [← Category.assoc,(seq f).zero,zero_comp]
    rfl

theorem form_onto (i : quotient f ≅ functions X) (aff : IsAffineOpen U) :
    Function.Surjective ((form f i).app U) := by
  have lineO : locallyFreeOne (functions X) := fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  intro y
  obtain ⟨x,hx⟩ := onto_affine (short f) lineO.acyclic U aff (i.inv.app U y)
  refine ⟨x,?_⟩
  change i.hom.app U ((seq f).g.app U x) = y
  rw [hx]
  change (i.inv ≫ i.hom).app U y = y
  rw [i.inv_hom_id]
  rfl

theorem project_exact (i : quotient f ≅ functions X) (free : locallyFreeOne L)
    {e : Γ(L,U)} (fr : FrameOn L U e) :
    Function.Exact ((pull f L).app U) ((project f (form f i) free).app U) := by
  intro y
  obtain ⟨r,rfl⟩ := (times_bij f fr).surjective y
  rw [project_apply f _ _ fr]
  constructor
  · intro h
    have z : (form f i).app U r = 0 :=
      (gen fr).injective (h.trans (zero_smul Γ(X,U) e).symm)
    obtain ⟨a,ha⟩ := (form_exact f i U r).mp z
    refine ⟨(show Γ(X,U) from a) • e,?_⟩
    rw [← times_unit,ha]
  · rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := (gen fr).surjective x
    rw [← times_unit] at hx
    have z := (form_exact f i U r).mpr ⟨a,(times_bij f fr).injective hx⟩
    rw [z]
    exact zero_smul Γ(X,U) e

theorem copies (i : quotient f ≅ functions X) (free : locallyFreeOne L) :
    Snapper.Copies L (directImage L f) := by
  let p := project f (form f i) free
  have z : pull f L ≫ p = 0 := by
    apply affine_frame_ext free
    intro V _ e fr x
    exact (project_exact f i free fr _).mpr ⟨x,rfl⟩
  let T := ShortComplex.mk _ _ z
  refine Snapper.Copies.step (S := T) ?_ (.one (Iso.refl L)) (.one (Iso.refl L))
  refine { exact := (ShortComplex.exact_iff_epi_kernel_lift T).mpr ?_
           mono_f := ?_
           epi_g := ?_ }
  · apply Snapper.onto_kernel (pull f L) p z
    intro x
    obtain ⟨V,hv,e,fr⟩ := free x
    exact ⟨V,hv,fun _ j => project_exact f i free (PointFrames.frame_restrict fr j)⟩
  · change Mono (pull f L)
    constructor
    intro M a b eq
    apply affine_frame_ext free
    intro V _ e fr s
    obtain ⟨r,hr⟩ := (gen fr).surjective (a.app V s)
    obtain ⟨t,ht⟩ := (gen fr).surjective (b.app V s)
    have h : (pull f L).app V (a.app V s) = (pull f L).app V (b.app V s) :=
      congrArg (fun u : M ⟶ directImage L f => u.app V s) eq
    rw [← hr,← ht,← times_unit,← times_unit] at h
    have := (short f).mono_f
    have rt : r = t := Snapper.mono_sections (seq f).f V ((times_bij f fr).injective h)
    rw [← hr,← ht,rt]
  · apply Snapper.epi_of_local p
    intro x
    obtain ⟨V,_,⟨aff,e,fr⟩,mem⟩ := LocalFrameMap.affine_frame free ⊤ x trivial
    obtain ⟨t,ht⟩ := form_onto f i aff (constantOne V)
    have he : p.app V (times f e t) = e := by
      unfold p
      rw [project_apply f _ _ fr,ht]
      exact one_smul Γ(X,V) e
    refine ⟨V,mem,?_⟩
    intro W j y
    obtain ⟨a,rfl⟩ := (fr W j).surjective y
    refine ⟨a • LocalFrameMap.res _ j (times f e t),?_⟩
    rw [p.app_smul,LocalFrameMap.naturality,he]

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.copies
