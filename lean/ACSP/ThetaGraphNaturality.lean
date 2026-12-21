import ACSP.ThetaGraphTranslation

/-! # Transporting the action through a morphism of sheaves

Use the graph resolution only on the source atlas. Every translated
class on this resolution comes from a cocycle because the initial
sheaf has vanishing first cohomology on each affine chart. The left
projection identifies the cocycle class. The right projection then
gives the desired compatibility, even if T.g is not an epimorphism.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X : Scheme.{0}} {R T : ShortComplex X.Modules} (a : R.X₁ ⟶ T.X₁)

set_option maxHeartbeats 800000

variable {t : X ⟶ X} (r : R ⟶ R.map (Scheme.Modules.pushforward t))
    (b : T ⟶ T.map (Scheme.Modules.pushforward t))
    (ha : r.τ₁ ≫ (Scheme.Modules.pushforward t).map a = a ≫ b.τ₁)

variable {k : Type} [Field k] [CharP k 2] {o : X} {s : X ⟶ X}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)

theorem firstMap_identity (L : X.Modules) (x : firstCohomology p D L) :
    firstMap p D (𝟙 L) x = x := by
  obtain ⟨z,rfl⟩ := (delta p D L).range.mkQ_surjective x
  rfl

variable [TopCat.Presheaf.IsFlasque R.X₂.presheaf]
    [TopCat.Presheaf.IsFlasque T.X₂.presheaf] [Mono R.f]

include ha in
theorem graph_naturality (over : t ≫ p = p) (ex : R.Exact) (van : affineAcyclic R.X₁)
    (x y : firstCohomology p D R.X₁)
    (eq : sectionComparison p D R y = translatedQuotient over r (sectionComparison p D R x)) :
    sectionComparison p D T (firstMap p D a y) =
      translatedQuotient over b (sectionComparison p D T (firstMap p D a x)) := by
  let S := graphResolution a
  have es : S.ShortExact := graph_exact a
  have : Mono S.f := es.mono_f
  have : Epi S.g := es.epi_g
  have : TopCat.Presheaf.IsFlasque S.X₂.presheaf := flasque_sum R.X₂ T.X₂
  let u := graphTranslate a r b ha
  let c := sectionComparison p D S
  have onto : Function.Surjective c := by
    have e := (compare_upstairs p D (𝟙 X) S es van).2
    rw [Category.id_comp] at e
    exact e
  have left (z : firstCohomology p D R.X₁) :
      quotientMap p (graphLeft a) (c z) = sectionComparison p D R z := by
    refine (sectionComparison_natural p D (graphLeft a) z).symm.trans ?_
    exact congrArg (sectionComparison p D R) (firstMap_identity p D R.X₁ z)
  have right (z : firstCohomology p D R.X₁) :
      quotientMap p (graphRight a) (c z) = sectionComparison p D T (firstMap p D a z) :=
    (sectionComparison_natural p D (graphRight a) z).symm
  obtain ⟨z,hz⟩ := onto (translatedQuotient over u (c x))
  have h : z = y := by
    apply sectionComparison_injective p D R ex
    rw [← left z,hz,translatedQuotient_natural u r over (graphLeft a)
      (graphMiddle_fst r b),left x,eq]
  subst z
  rw [← right y,hz,translatedQuotient_natural u b over (graphRight a)
    (graphMiddle_snd r b),right x]

end
end ACSP.Inversion.ProjectivePair.Cech

