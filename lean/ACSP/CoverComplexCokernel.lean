import ACSP.CoverComplexShift
import ACSP.CoverComplexExact

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) {M N : X.Modules}

open CategoryTheory.Limits

variable {S : ShortComplex X.Modules} (e : S.ShortExact)

variable [CharP k 2] [IsAffineHom (pullback.diagonal (terminal.from X))]

include e in
theorem finite_coker (cov : LineAtlas.Covers W) (aff : ∀ i, IsAffineOpen (W i))
    (van : affineAcyclic S.X₁) (small : finite p W S.X₁ 1) :
    FiniteModulo ⊤ (LinearMap.range (onSections p S.g ⊤)) := by
  apply FiniteModulo.injective _ (aug_injective p W S.X₃ cov)
  apply (shift p W e aff van 0 small).mono
  · rintro _ ⟨z,_,rfl⟩
    exact aug_cycle p W S.X₃ z
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,rfl⟩ := glue p W S.X₂ cov hx
    exact ⟨_,⟨s,rfl⟩,(act_aug p W S.g s).symm⟩

include e in
theorem finite_next [Fintype ι] [TopCat.Presheaf.IsFlasque S.X₂.presheaf]
    (aff : ∀ i, IsAffineOpen (W i)) (van : affineAcyclic S.X₁) (n : ℕ)
    (small : finite p W S.X₁ (n+2)) : finite p W S.X₃ (n+1) := by
  unfold finite
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  apply (shift p W e aff van (n+1) small).mono le_rfl
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb,rfl⟩ := flasque_bound p W S.X₂ (n+1) hx
  exact ⟨_,act_faces p W S.g hb,commute p W S.g b⟩

end
end ACSP.Polarization.Finiteness.CoverComplex
