import ACSP.AffinePairAtlas
import ACSP.TensorSquareOrigin
import ACSP.ProjectiveComplement

/-! # The fixed chart and the complementary factor using only affine neighborhoods -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section
variable {X : Scheme.{0}} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {L M : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}

section
variable (e : Spec (CommRingCat.of k) ⟶ X) (j : AffinePairs X)

include j in
theorem prescribed_affine [CompactSpace X] (inv : s ≫ s = 𝟙 X) (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e)
    (T : LocalSquare α η U) (inside : origin e ∈ U) :
    ∃ D : Atlas X s (origin e), D.U (origin e) = U := by
  classical
  have := j.separated
  obtain ⟨D,le⟩ := j.atlas s inv (closed_origin e rat) (fixed_origin e fix) inside
  let V (x : X) := if x = origin e then U else D.U x
  have bigger (x : X) : D.U x ≤ V x := by
    unfold V
    split
    · subst x; exact le
    · exact le_rfl
  refine ⟨⟨V,D.I,D.origin,?_,?_,?_,?_⟩,ite_eq_left rfl⟩
  · intro x
    obtain ⟨i,hi,h⟩ := D.covers x
    exact ⟨i,hi,bigger i h⟩
  · intro i
    unfold V
    split
    · exact T.affine
    · exact D.affine i
  · intro i z
    unfold V
    split
    · exact stable_iff inv T z
    · exact D.stable i z
  · intro i
    unfold V
    split
    · exact iff_of_true inside (by assumption)
    · exact D.unique i

end
namespace SectionProduct
variable (P : SectionProduct L M) (h : P.IsSquare)
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L) (j : AffinePairs X)

include j in
theorem at_fixed_affine (inv : s ≫ s = 𝟙 X) {o : X} (fix : s o = o) :
    ∃ U : X.Opens, o ∈ U ∧ Nonempty (LocalSquare α (P.onSquare h α) U) := by
  have := j.separated
  obtain ⟨V,inside,frame⟩ := h o
  obtain ⟨U,aff,mem,le,st⟩ := j.invariant s inv inside (by rwa [fix])
  exact ⟨U,mem,⟨P.chart h α aff (fun x hx => (st x).mpr hx) (frame U le)⟩⟩

end SectionProduct

namespace TensorSquare
variable (T : TensorSquare L M) {e : Spec (CommRingCat.of k) ⟶ X}

def affineInversion [CompactSpace X] [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] [IsAlgClosed k]
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L) [IsIso α]
    (j : AffinePairs X)
    (inv : s ≫ s = 𝟙 X) (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e) (over : s ≫ p = p) :
    InversionData p M inv e over := by
  let r := normalize_symmetry α inv rat over T.line
  let β := scalarMap p L r.choose ≫ α
  let H := T.toSectionProduct.at_fixed_affine T.square β j inv (fixed_origin e fix)
  let loc := H.choose_spec.2.some
  let d := prescribed_affine e j inv rat fix loc H.choose_spec.1
  let c := fixed_chart e rat fix over r.choose_spec loc d.choose d.choose_spec
  exact ⟨_,T.toSectionProduct.linearized T.square β r.choose_spec,d.choose,
    c.choose,c.choose_spec.2.1,c.choose_spec.2.2⟩

end TensorSquare

section
variable {X Z : Over (Spec (CommRingCat.of k))} [IsProper Z.hom]
    (e : AffinePairs Z.left)

include e in
theorem complement_affine (j : X ⟶ Z) (r : Z ⟶ X) (split : j ≫ r = 𝟙 X) :
    AffinePairs X.left := by
  have : IsSeparated (r.left ≫ X.hom) := by rw [Over.w]; infer_instance
  have : IsSeparated r.left := IsSeparated.of_comp r.left X.hom
  have : IsClosedImmersion (j.left ≫ r.left) := by
    rw [← Over.comp_left,split]
    exact inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  have := IsClosedImmersion.of_comp j.left r.left
  exact AffinePairs.closed j.left e

include e in
theorem quotient_affine_atlas [GrpObj Z] :
    Nonempty (Atlas Z.left (inverseMap Z) (origin (identityPoint Z))) := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have := e.separated
  obtain ⟨D,_⟩ := e.atlas _ (inverseMap_twice Z)
    (closed_origin _ (identityPoint_over Z)) (fixed_origin _ (identityPoint_fixed Z))
    (show origin (identityPoint Z) ∈ (⊤ : Z.left.Opens) from trivial)
  exact ⟨D⟩

end
end
end ACSP.Inversion.ProjectivePair.Cech

