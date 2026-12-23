import ACSP.OrbitSaturation

/-! # An invariant open subscheme gives an open immersion on quotients -/
namespace ACSP.FreeAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {G : Type} [Group G] {U V Y X Z : Scheme.{0}}
set_option maxHeartbeats 1500000

variable {p : Y ⟶ X} {q : U ⟶ V} [Etale p] [Surjective p] [IsFinite p]
  [Etale q] [Surjective q] [IsFinite q]

theorem open_comparison (T : Translations p G) (R : Translations q G)
    (i : U ⟶ Y) [IsOpenImmersion i] (comm : ∀ g, R.d g ≫ i = i ≫ T.d g)
    (j : V ⟶ X) (fac : q ≫ j = i ≫ p) :
    IsOpenImmersion j ∧ p ⁻¹' Set.range j = Set.range i := by
  have sat := saturation T i R.d comm
  constructor
  · let W : X.Opens := ⟨Set.range (i ≫ p),image_open T i R.d comm⟩
    have h : Set.range (i ≫ p) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact le_rfl
    let r := IsOpenImmersion.lift W.ι (i ≫ p) h
    have hr : r ≫ W.ι = i ≫ p := IsOpenImmersion.lift_fac ..
    have sq := IsOpenImmersion.isPullback r i W.ι p hr.symm (by
      ext y
      change p y ∈ Set.range W.ι ↔ y ∈ Set.range i
      rw [Scheme.Opens.range_ι,← sat]
      rfl)
    have : IsFinite r := MorphismProperty.of_isPullback sq.flip inferInstance
    have : Etale r := MorphismProperty.of_isPullback sq.flip inferInstance
    have : Surjective r := MorphismProperty.of_isPullback sq.flip inferInstance
    have inv : ∀ a, R.d a ≫ r = r := by
      intro a
      rw [← cancel_mono W.ι,Category.assoc,hr,← Category.assoc,comm,Category.assoc,T.over]
    let R' : Translations r G :=
      ⟨R.d,inv,R.one,R.mul,by
        intro K _ _ x y e
        have eq := congrArg (fun u => u ≫ W.ι) e
        simp only [Category.assoc,hr] at eq
        obtain ⟨g,hg⟩ := T.transitive (x ≫ i) (y ≫ i) (by simpa only [Category.assoc] using eq)
        exact ⟨g,(cancel_mono i).mp (by rw [Category.assoc,comm,← Category.assoc,hg])⟩⟩
    obtain ⟨l,hl⟩ := R.descends r inv
    obtain ⟨m,hm⟩ := R'.descends q R.over
    have := Flat.epi_of_flat_of_surjective q
    have := Flat.epi_of_flat_of_surjective r
    have : IsIso l := ⟨m,by rw [← cancel_epi q,← Category.assoc,hl,hm,Category.comp_id],
      by rw [← cancel_epi r,← Category.assoc,hm,hl,Category.comp_id]⟩
    have ej : j = l ≫ W.ι := by rw [← cancel_epi q,fac,← Category.assoc,hl,hr]
    rw [ej]
    infer_instance
  · rw [← fac] at sat
    have eq : Set.range (q ≫ j) = Set.range j := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨q u,rfl⟩
      · rintro ⟨v,rfl⟩
        obtain ⟨u,rfl⟩ := q.surjective v
        exact ⟨u,rfl⟩
    rwa [eq] at sat

end
end ACSP.FreeAction
