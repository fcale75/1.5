import ACSP.LineCohomologyFinite

/-! # Vanishing of cohomology detected by a finite affine cover -/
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
theorem lift_cycle (aff : ∀ i, IsAffineOpen (W i)) (van : affineAcyclic S.X₁)
    (n : ℕ) (exact : cycles p W S.X₁ (n+2) ≤ boundaries p W S.X₁ (n+1)) :
    cycles p W S.X₃ (n+1) ≤ (cycles p W S.X₂ (n+1)).map (act p W S.g) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := lift_positive p W e aff van n x hx.1
  obtain ⟨z,hz,dz⟩ := derivative p W e (n+1) y hy hx
  obtain ⟨w,hw,dw⟩ := exact hz
  refine ⟨y - act p W S.f w,⟨Submodule.sub_mem _ hy (act_faces p W S.f hw),?_⟩,?_⟩
  · change diff p W S.X₂ _ = 0
    rw [map_sub,commute,dw,dz,sub_self]
  · rw [map_sub,zero,sub_zero]

open FirstPull
variable [Fintype ι]

theorem sheaf_zero (cov : LineAtlas.Covers W) (aff : ∀ i, IsAffineOpen (W i))
    (n : ℕ) (acyclic : affineAcyclic M)
    (exact : cycles p W M (n+2) ≤ boundaries p W M (n+1)) :
    Subsingleton (sheafGroup p M (n+1)) := by
  induction n generalizing M with
  | _ =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have e : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι M)) }
    have : TopCat.Presheaf.IsFlasque S.X₂.presheaf := injective_module_flasque (Injective.under M)
    first
    | have c := lift_cycle p W e aff acyclic 0 exact
      have sur : Function.Surjective (onSections p S.g ⊤) := by
        intro v
        obtain ⟨x,hx,eq⟩ := c (aug_cycle p W S.X₃ v)
        obtain ⟨s,rfl⟩ := glue p W S.X₂ cov hx
        exact ⟨s,aug_injective p W S.X₃ cov ((act_aug p W S.g s).symm.trans eq)⟩
      have gone (x : sheafGroup p S.X₁ 1) : x = 0 := by
        obtain ⟨y,rfl⟩ := onto p e 0 x
        obtain ⟨v,rfl⟩ := (sectionsEquiv p S.X₃).surjective y
        obtain ⟨s,rfl⟩ := sur v
        rw [← natural]
        exact (Snapper.exact_right p e 0 _).mpr ⟨_,rfl⟩
      exact ⟨fun x y => (gone x).trans (gone y).symm⟩
    | rename_i n ih
      have c := lift_cycle p W e aff acyclic (n+1) exact
      have z : cycles p W S.X₃ (n+2) ≤ boundaries p W S.X₃ (n+1) := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := c hx
        obtain ⟨b,hb,rfl⟩ := flasque_bound p W S.X₂ (n+1) hy
        exact ⟨_,act_faces p W S.g hb,commute p W S.g b⟩
      have := ih (quotient_affine e acyclic) z
      exact Function.Surjective.subsingleton (onto p e (n+1))

end
end ACSP.Polarization.Finiteness.CoverComplex
