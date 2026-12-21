import ACSP.CechPointExact
import ACSP.CechFirstComposition

/-! # Pullback commutes with the connecting map

Embed the target sequence into the resolution of its kernel.
This makes it possible to compare representatives on two different
covers by the image of the same global section.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o} {S : ShortComplex X.Modules}

set_option maxHeartbeats 800000

open CategoryTheory.Limits

theorem resolution_map (ex : S.ShortExact) :
    ∃ m : S ⟶ resolutionOne S.X₁, m.τ₁ = 𝟙 S.X₁ := by
  have : Mono S.f := ex.mono_f
  have : Epi S.g := ex.epi_g
  let R := resolutionOne S.X₁
  let b := Injective.factorThru (Injective.ι S.X₁) S.f
  have hb : S.f ≫ b = R.f := Injective.comp_factorThru _ _
  have hz : S.f ≫ b ≫ R.g = 0 := by rw [← Category.assoc,hb,R.zero]
  exact ⟨⟨𝟙 _,b,ex.exact.desc _ hz,by rw [Category.id_comp,hb],
    (ex.exact.g_desc _ hz).symm⟩,rfl⟩

variable {Y : Scheme.{0}} {w : Y} {v : Y ⟶ Y} {E : Atlas Y v w}
    {q : Y ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {T : ShortComplex Y.Modules}
    [CharP k 2]

attribute [local instance] resolution_flasque image_flasque

theorem RelatedSection.pull
    (ex : T.ShortExact) (van : affineAcyclic T.X₁)
    (a : S ⟶ T.map (Scheme.Modules.pushforward f))
    {x : firstCohomology p D S.X₁} {y : sectionQuotient p S}
    (h : RelatedSection p D S x y) {x' : firstCohomology (f ≫ p) E T.X₁}
    (h' : RelatedSection (f ≫ p) E T x' (pushQuotient p f T (quotientMap p a y))) :
    pullFirstOver (show f ≫ p = f ≫ p from rfl) D E van a.τ₁ x = x' := by
  obtain ⟨m,hm⟩ := resolution_map ex
  let R := resolutionOne T.X₁
  let B := R.map (Scheme.Modules.pushforward f)
  have hb := RelatedSection.map p D (pushComplexMap f m) (RelatedSection.map p D a h)
  have hc := RelatedSection.map (f ≫ p) E m h'
  rw [hm,firstMap_identity] at hc
  change RelatedSection p D B
    (firstMap p D ((Scheme.Modules.pushforward f).map m.τ₁) (firstMap p D a.τ₁ x)) _ at hb
  rw [hm,CategoryTheory.Functor.map_id,firstMap_identity] at hb
  apply (firstIdentification (f ≫ p) E T.X₁ van).injective
  rw [pullFirstOver_class]
  change pushQuotient p f R (sectionComparison p D B (firstMap p D a.τ₁ x)) =
    sectionComparison (f ≫ p) E R x'
  exact (congrArg (pushQuotient p f R) ((related_exists p D B _).choose_spec.unique hb)).trans
    ((quotientMap_push p f m _).trans ((related_exists (f ≫ p) E R _).choose_spec.unique hc).symm)

namespace PointSequence
variable (A : PointSequence p D S) (B : PointSequence q E T)

theorem pull_connect (hf : f ≫ p = q) (van : affineAcyclic T.X₁)
    (a : S ⟶ T.map (Scheme.Modules.pushforward f))
    (unit : a.τ₃.app ⊤ (A.trivialize 1) = B.trivialize 1) (c : k) :
    pullFirstOver hf D E van a.τ₁ (A.connect c) = B.connect c := by
  subst q
  have e : pushQuotient p f T (quotientMap p a (A.sectionClass 1)) = B.sectionClass 1 :=
    congrArg (onSections (f ≫ p) T.g ⊤).range.mkQ unit
  have one : pullFirstOver (show f ≫ p = f ≫ p from rfl) D E van a.τ₁
      (A.connect 1) = B.connect 1 := by
    apply RelatedSection.pull B.ex van a (A.related 1)
    rw [e]
    exact B.related 1
  have eq := congrArg (fun z => c • z) one
  simpa only [← map_smul,smul_eq_mul,mul_one] using eq

end PointSequence

end
end ACSP.Inversion.ProjectivePair.Cech

