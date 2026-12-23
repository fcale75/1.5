import ACSP.OrbitCoverProducts
import ACSP.QuotientGroupObject

/-! # Descending the group law to a quotient by translations

A quotient map of schemes suffices. Translation by (a,b) on the
square changes the product by ab. Translation by a changes the
inverse by a⁻¹. These facts give both descended operations.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

namespace OrbitMap
variable [GrpObj Y] [IsCommMonObj Y]

theorem translate_product (a b : pt ⟶ Y) :
    (rightTranslate a ⊗ₘ rightTranslate b) ≫ μ[Y] =
      μ[Y] ≫ rightTranslate (a*b) := by
  let p := fst Y Y
  let q := snd Y Y
  have e : μ[Y] = p * q := by
    rw [Hom.mul_def]
    unfold p q
    rw [lift_fst_snd,Category.id_comp]
  rw [e,comp_mul]
  have fst' : (rightTranslate a ⊗ₘ rightTranslate b) ≫ p = p ≫ rightTranslate a :=
    tensorHom_fst _ _
  have snd' : (rightTranslate a ⊗ₘ rightTranslate b) ≫ q = q ≫ rightTranslate b :=
    tensorHom_snd _ _
  rw [fst',snd']
  simp only [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,comp_toBase]
  ac_rfl

theorem translate_inverse (a : pt ⟶ Y) :
    rightTranslate a ≫ ι[Y] = ι[Y] ≫ rightTranslate a⁻¹ := by
  rw [GrpObj.inv_eq_inv,GrpObj.comp_inv,Category.comp_id,rightTranslate,rightTranslate,
    mul_inv,comp_mul,Category.comp_id,← Category.assoc,comp_toBase,GrpObj.comp_inv]

variable [IsAlgClosed k] [IsProper Y.hom] [IsProper X.hom]

theorem group_quotient {G : Type} [Group G] (φ : G →* (pt ⟶ Y)) (f : Y ⟶ X)
    [Etale f.left] [Surjective f.left]
    (A : OrbitMap f (fun a : G => rightTranslate (φ a))) :
    ∃ (_ : GrpObj X) (_ : IsMonHom f), (onPoints f).ker = φ.range := by
  have := proper_tensor X X
  have := proper_tensor Y Y
  obtain ⟨et,sur⟩ := tensor_cover f f
  have mult : ∃ m : X ⊗ X ⟶ X, (f ⊗ₘ f) ≫ m = μ[Y] ≫ f := by
    refine OrbitMap.descend (G := G × G) A.square (μ[Y] ≫ f) ?_
    intro g
    rw [← Category.assoc,translate_product,Category.assoc,← map_mul]
    exact congrArg (fun u => μ[Y] ≫ u) (A.over (g.1 * g.2))
  have neg : ∃ i : X ⟶ X, f ≫ i = ι[Y] ≫ f := by
    refine OrbitMap.descend (G := G) A (ι[Y] ≫ f) ?_
    intro g
    rw [← Category.assoc,translate_inverse,Category.assoc,← map_inv]
    exact congrArg (fun u => ι[Y] ≫ u) (A.over (g⁻¹))
  obtain ⟨m,hm⟩ := mult
  obtain ⟨i,hi⟩ := neg
  have := epi f
  have := triple_epi f
  let _ := QuotientGroup.group f m i hm hi
  have := QuotientGroup.quotient_hom f m i hm hi
  refine ⟨inferInstance,inferInstance,?_⟩
  ext a
  change a ≫ f = 1 ↔ a ∈ φ.range
  have image (g : G) : φ g ≫ f = 1 := by
    have e := congrArg (fun u => (1 : pt ⟶ Y) ≫ u) (A.over g)
    rwa [← Category.assoc,translate_point,_root_.one_mul,one_comp] at e
  constructor
  · intro ha
    obtain ⟨g,hg⟩ := A.fiber 1 a (by rw [ha,one_comp])
    rw [translate_point,_root_.one_mul] at hg
    exact ⟨g,hg⟩
  · rintro ⟨g,rfl⟩
    exact image g

end OrbitMap

end
end ACSP.Inversion.ProjectivePair.Cech
