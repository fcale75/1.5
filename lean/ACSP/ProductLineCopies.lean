import ACSP.AffineProductSections
import ACSP.FrameCopies

/-! # Direct image of the pulled back line bundle for a finite test algebra -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

namespace FirstSpace
open ACSP.TwoLines.FiniteKernel
variable {C D : FirstSpace k} (Q : Coefficients D A) (π : Map C D)
    (b : Basis I k A)

open Scheme.Modules
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
namespace Coefficients

def expansion : copies C.L I ⟶ (pushforward π.f).obj D.L :=
  Limits.biproduct.desc (fun i => π.lift ≫ (pushforward π.f).map (Q.multiply (b i)))

theorem expansion_component (i : I) :
    copyIn C.L i ≫ Q.expansion π b =
      π.lift ≫ (pushforward π.f).map (Q.multiply (b i)) :=
  Limits.biproduct.ι_desc _ _

theorem expansion_frame (U : C.X.Opens) (e : Γ(C.L,U)) (c : I → Γ(C.X,U)) :
    (Q.expansion π b).app U (∑ i, (copyIn C.L i).app U (c i • e)) =
      (∑ i, π.f.app U (c i) * Q.localMap (π.f ⁻¹ᵁ U) (b i)) •
        (show Γ(D.L,π.f ⁻¹ᵁ U) from π.lift.app U e) := by
  rw [map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change (copyIn C.L i ≫ Q.expansion π b).app U (c i • e) = _
  rw [Q.expansion_component]
  change (Q.multiply (b i)).app (π.f ⁻¹ᵁ U) (π.lift.app U (c i • e)) = _
  erw [π.lift.app_smul]
  change Q.localMap (π.f ⁻¹ᵁ U) (b i) • π.f.app U (c i) • (show Γ(D.L,π.f ⁻¹ᵁ U) from π.lift.app U e) = _
  rw [mul_smul,smul_comm]

theorem expansion_iso (sq : IsPullback π.f Q.projection.left C.p (base k A).hom)
    (line : LocalFrameMap.locallyFreeOne C.L) (l : (pullback π.f).obj C.L ≅ D.L)
    (hl : π.lift = alongSection l) : IsIso (Q.expansion π b) := by
  apply LocalFrameMap.iso_on_frames line
  intro U aff e fr
  have gen : TensorFrame.Generator Γ(D.X,π.f ⁻¹ᵁ U)
      (show Γ(D.L,π.f ⁻¹ᵁ U) from π.lift.app U e) := by
    rw [hl]
    exact frame_generator (alongSection_frame l fr)
  have h := gen.comp (Q.affine_basis π b sq aff)
  apply (Function.Bijective.of_comp_iff _ (copy_basis C.p I fr)).mp
  have eq := funext (Q.expansion_frame π b U e)
  exact (congrArg Function.Bijective eq).mpr h

end Coefficients
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
