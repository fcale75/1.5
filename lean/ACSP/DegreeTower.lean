import ACSP.DegreeAffineTower

/-! # Degrees multiply in towers of finite flat covers -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [Flat f] [Surjective f] [IsFinite g] [Flat g] [Surjective g]

theorem rank_tower_scheme (z : Z) :
    ∃ y : Y, (f ≫ g).finrank z = f.finrank y * g.finrank z := by
  obtain ⟨R,i,_,a,rfl⟩ := Z.exists_Spec_apply_eq z
  let j := pullback.fst g i
  let p := pullback.snd g i
  let u := pullback.fst f j
  let q := pullback.snd f j
  obtain ⟨b,_⟩ := p.surjective a
  obtain ⟨c,_⟩ := q.surjective b
  have : Nonempty (Spec R) := ⟨a⟩
  have : Nonempty (pullback g i : Scheme) := ⟨b⟩
  have : Nonempty (pullback f j : Scheme) := ⟨c⟩
  have : AlgebraicGeometry.IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i
  have : AlgebraicGeometry.IsIntegral (pullback g i) := isIntegral_of_isOpenImmersion j
  have : AlgebraicGeometry.IsIntegral (pullback f j) := isIntegral_of_isOpenImmersion u
  have h : IsPullback u (q ≫ p) (f ≫ g) i :=
    (IsPullback.of_hasPullback f j).paste_vert (IsPullback.of_hasPullback g i)
  refine ⟨j b,?_⟩
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ h,
    ← Scheme.Hom.finrank_pullback_snd f j,← Scheme.Hom.finrank_pullback_snd g i]
  exact affine_tower q p b a

theorem tower [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] :
    degree (f ≫ g) = degree f * degree g := by
  let z := Classical.arbitrary Z
  obtain ⟨y,h⟩ := rank_tower_scheme f g z
  rw [degree_eq _ z,degree_eq f y,degree_eq g z,h]

end
end ACSP.FiniteDegree
