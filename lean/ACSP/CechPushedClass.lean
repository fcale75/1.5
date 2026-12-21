import ACSP.ThetaLevelPullback

/-! # Computing a class on the inverse image cover

The same class is obtained using any flasque middle term, provided
one keeps track of its image in the quotient of global sections.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (E : Atlas Y v w)
    (f : Y ⟶ X) {R T : ShortComplex Y.Modules}

set_option maxHeartbeats 800000

def pushComplexMap (m : R ⟶ T) :
    R.map (Scheme.Modules.pushforward f) ⟶ T.map (Scheme.Modules.pushforward f) where
  τ₁ := (Scheme.Modules.pushforward f).map m.τ₁
  τ₂ := (Scheme.Modules.pushforward f).map m.τ₂
  τ₃ := (Scheme.Modules.pushforward f).map m.τ₃
  comm₁₂ := by
    let H := Scheme.Modules.pushforward f
    change H.map m.τ₁ ≫ H.map T.f = H.map R.f ≫ H.map m.τ₂
    rw [← H.map_comp,← H.map_comp,m.comm₁₂]
  comm₂₃ := by
    let H := Scheme.Modules.pushforward f
    change H.map m.τ₂ ≫ H.map T.g = H.map R.g ≫ H.map m.τ₃
    rw [← H.map_comp,← H.map_comp,m.comm₂₃]

theorem quotientMap_push (m : R ⟶ T)
    (z : sectionQuotient p (R.map (Scheme.Modules.pushforward f))) :
    pushQuotient p f T (quotientMap p (pushComplexMap f m) z) =
      quotientMap (f ≫ p) m (pushQuotient p f R z) := by
  obtain ⟨v,rfl⟩ := (onSections p (R.map (Scheme.Modules.pushforward f)).g ⊤).range.mkQ_surjective z
  rfl

variable [CharP k 2]

def pushedClass (R : ShortComplex Y.Modules) [TopCat.Presheaf.IsFlasque R.X₂.presheaf] :
    firstCohomology p D ((Scheme.Modules.pushforward f).obj R.X₁) →ₗ[k]
      sectionQuotient (f ≫ p) R := by
  let A := R.map (Scheme.Modules.pushforward f)
  have : TopCat.Presheaf.IsFlasque A.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf f.base
  exact (pushQuotient p f R).toLinearMap.comp (sectionComparison p D A)

variable [TopCat.Presheaf.IsFlasque R.X₂.presheaf] [TopCat.Presheaf.IsFlasque T.X₂.presheaf]

theorem pushedClass_natural (m : R ⟶ T)
    (z : firstCohomology p D ((Scheme.Modules.pushforward f).obj R.X₁)) :
    quotientMap (f ≫ p) m (pushedClass p D f R z) =
      pushedClass p D f T (firstMap p D ((Scheme.Modules.pushforward f).map m.τ₁) z) := by
  let H := Scheme.Modules.pushforward f
  have : TopCat.Presheaf.IsFlasque (R.map H).X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf f.base
  have : TopCat.Presheaf.IsFlasque (T.map H).X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque T.X₂.presheaf f.base
  exact (quotientMap_push p f m (sectionComparison p D (R.map H) z)).symm.trans
    (congrArg (pushQuotient p f T) (sectionComparison_natural p D (pushComplexMap f m) z).symm)

theorem pushedClass_graph [Mono R.f] (ex : R.Exact) (van : affineAcyclic R.X₁)
    (a : R.X₁ ⟶ T.X₁) (z : firstCohomology p D ((Scheme.Modules.pushforward f).obj R.X₁))
    (y : firstCohomology (f ≫ p) E R.X₁)
    (hy : sectionComparison (f ≫ p) E R y = pushedClass p D f R z) :
    sectionComparison (f ≫ p) E T (firstMap (f ≫ p) E a y) =
      pushedClass p D f T (firstMap p D ((Scheme.Modules.pushforward f).map a) z) := by
  let S := graphResolution a
  have es : S.ShortExact := graph_exact a
  have : Mono S.f := es.mono_f
  have : TopCat.Presheaf.IsFlasque S.X₂.presheaf := flasque_sum R.X₂ T.X₂
  obtain ⟨x,hx⟩ := (compare_upstairs p E f S es van).2 (pushedClass p D f S z)
  have eq : x = y := by
    apply sectionComparison_injective (f ≫ p) E R ex
    rw [hy,← firstMap_identity (f ≫ p) E R.X₁ x]
    refine (sectionComparison_natural (f ≫ p) E (graphLeft a) x).trans ?_
    rw [hx]
    refine (pushedClass_natural p D f (graphLeft a) z).trans ?_
    change pushedClass p D f R (firstMap p D ((Scheme.Modules.pushforward f).map (𝟙 R.X₁)) z) = _
    rw [(Scheme.Modules.pushforward f).map_id,firstMap_identity]
  subst y
  refine (sectionComparison_natural (f ≫ p) E (graphRight a) x).trans ?_
  rw [hx]
  exact pushedClass_natural p D f (graphRight a) z

end
end ACSP.Inversion.ProjectivePair.Cech

