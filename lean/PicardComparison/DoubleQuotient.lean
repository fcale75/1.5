import DoubleBasis
import AffineGenerator
import ACSP.CoverComplexSequence
import ACSP.SnapperLocalExact
import ACSP.OpenFrameExtension
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LocallyNoetherian.FiniteFlatTrace

/-! # The quotient of a finite flat double cover by the structure sheaf -/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
noncomputable section
set_option maxHeartbeats 2700000
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

abbrev direct := (Scheme.Modules.pushforward f).obj (functions Y)
abbrev unitMap : functions X ⟶ direct f :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
abbrev quotient := cokernel (unitMap f)
abbrev seq : ShortComplex X.Modules := ShortComplex.mk _ _ (cokernel.condition (unitMap f))

variable [AlgebraicGeometry.IsReduced X] [Surjective f] [QuasiCompact f]

theorem short : (seq f).ShortExact := by
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have : Mono (unitMap f) := by
    constructor
    intro Z a b e
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply f.app_injective U
    exact congrArg (fun i : Z ⟶ direct f => i.app U x) e
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (unitMap f)) }

theorem quotient_frame {U : X.Opens} (aff : IsAffineOpen U)
    (t : Γ(Y,f ⁻¹ᵁ U))
    (basis : Function.Bijective (fun x : Γ(X,U) × Γ(X,U) =>
      (f.app U) x.1 + (f.app U) x.2 * t)) :
    TensorFrame.Generator Γ(X,U) ((seq f).g.app U t) := by
  have se := short f
  have := se.mono_f
  have ex := se.exact.map_of_mono_of_preservesKernel (Scheme.Modules.toPresheaf X)
    inferInstance inferInstance
  have free : locallyFreeOne (functions X) := fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  have zero (r : Γ(X,U)) : (seq f).g.app U ((unitMap f).app U r) = 0 := by
    change ((seq f).f ≫ (seq f).g).app U r = 0
    rw [(seq f).zero]
    rfl
  constructor
  · intro r s h
    change r • (seq f).g.app U t = s • (seq f).g.app U t at h
    have z : (seq f).g.app U ((r-s) • (show Γ(direct f,U) from t)) = 0 := by
      rw [(seq f).g.app_smul,sub_smul,h,sub_self]
    obtain ⟨a,ha⟩ := TopCat.Presheaf.sections_exact_of_exact (U := U) ex
      (s := (r-s) • (show Γ(direct f,U) from t)) z
    have eq : (a, (0 : Γ(X,U))) = ((0 : Γ(X,U)), r-s) := by
      apply basis.injective
      simp only [map_zero,zero_mul,add_zero,zero_add]
      exact ha
    exact sub_eq_zero.mp (congrArg Prod.snd eq).symm
  · intro y
    obtain ⟨x,rfl⟩ := onto_affine se free.acyclic U aff y
    obtain ⟨⟨r,s⟩,hx⟩ := basis.surjective x
    refine ⟨s,?_⟩
    change (unitMap f).app U r + s • (show Γ(direct f,U) from t) = x at hx
    change s • (seq f).g.app U t = _
    rw [← hx,map_add,zero,zero_add,(seq f).g.app_smul]

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.quotient_frame
