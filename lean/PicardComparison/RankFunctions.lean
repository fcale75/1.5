import ACSP.DegreeTower
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Independent functions on an affine open of a finite flat cover -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000

def independentFunctions {R T : Type} [CommRing R] [CommRing T] (u : R →+* T) (d : ℕ) : Prop :=
  ∃ b : Fin d → T, ∀ c : Fin d → R, (∑ i, b i * u (c i)) = 0 → ∀ i, c i = 0

lemma independent_comp {R T W : Type} [CommRing R] [CommRing T] [CommRing W]
    {u : R →+* T} (v : T →+* W) (hv : Function.Surjective v) (d : ℕ)
    (h : independentFunctions (v.comp u) d) : independentFunctions u d := by
  obtain ⟨b,lin⟩ := h
  choose a ha using fun i => hv (b i)
  refine ⟨a,fun c z => lin c ?_⟩
  simpa only [map_sum,map_mul,map_zero,ha,RingHom.comp_apply] using congrArg v z

theorem rank_functions {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral Y]
    {U : Y.Opens} (aff : IsAffineOpen U) (ne : (U : Set Y).Nonempty) :
    independentFunctions (f.app U).hom (degree f) := by
  have : IsAffine U.toScheme := aff
  let t : U.toScheme := ⟨ne.choose,ne.choose_spec⟩
  let g := f ∣_ U
  have : IsAffine (f ⁻¹ᵁ U).toScheme := aff.preimage f
  have : Nonempty U.toScheme := ⟨t⟩
  have : IsDomain Γ(U.toScheme,⊤) := inferInstance
  have h : independentFunctions g.appTop.hom (degree f) := by
    let := g.appTop.hom.toAlgebra
    have d : degree f = Module.finrank Γ(U.toScheme,⊤) Γ((f ⁻¹ᵁ U).toScheme,⊤) := by
      rw [degree_eq f (U.ι t),← Scheme.Hom.finrank_of_isPullback _ _ _ _
        (isPullback_morphismRestrict f U).flip t,affine_rank]
      exact rank_domain _ _
    obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank d.le
    refine ⟨b,fun c z => Fintype.linearIndependent_iff.mp hb c ?_⟩
    simp only [Algebra.smul_def,mul_comm]
    exact z
  unfold g at h
  rw [morphismRestrict_appTop] at h
  erw [CommRingCat.hom_comp] at h
  have h' := independent_comp _ (ConcreteCategory.bijective_of_isIso
    (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op)).surjective _ h
  exact (congrArg (fun V => independentFunctions (f.app V).hom (degree f)) U.ι_image_top).mp h'

end
end ACSP.FiniteDegree
