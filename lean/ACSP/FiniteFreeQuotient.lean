import ACSP.FiniteOrbitAffine
import ACSP.OrbitFiniteType
import ACSP.TranslationGroupLaw

/-! # Reduction to quotients of schemes by free finite group actions

The input concerns schemes without a group law. It is the finite constant
group case of Stacks 07S6. The representation of the quotient as a
scheme suffices, with finite étale projection and the orbit description
on rational points. Properness and integrality, the group structure
and the kernel description are proved here.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

/-- Freeness is tested on points over all nonempty schemes. -/
def freeFiniteQuotients (k : Type) [Field k] : Prop :=
  ∀ (Y : Over (Spec (CommRingCat.of k))) [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral Y.left] (G : Type) [Group G] [Finite G]
    (d : G → (Y ⟶ Y)), d 1 = 𝟙 Y → (∀ g h, d (g*h) = d g ≫ d h) →
    (∀ (T : Over (Spec (CommRingCat.of k))) [Nonempty T.left] (x : T ⟶ Y) (g : G),
      x ≫ d g = x → g = 1) →
    (∀ y : Y.left, ∃ U : Y.left.Opens, IsAffineOpen U ∧ ∀ g, (d g).left y ∈ U) →
    ∃ (X : Over (Spec (CommRingCat.of k))) (f : Y ⟶ X),
      IsFinite f.left ∧ Etale f.left ∧ Surjective f.left ∧ OrbitMap f d

theorem translate_free [GrpObj Y] (T : Over S) [Nonempty T.left] (x : T ⟶ Y)
    (a : pt ⟶ Y) (e : x ≫ rightTranslate a = x) : a = 1 := by
  rw [rightTranslate,comp_mul,Category.comp_id,← Category.assoc,comp_toBase] at e
  have h : toBase T ≫ a = 1 := mul_left_cancel (e.trans (_root_.mul_one x).symm)
  have : Surjective T.hom := by
    constructor
    exact fun z => ⟨Classical.arbitrary T.left,Subsingleton.elim _ _⟩
  have := Flat.epi_of_flat_of_surjective T.hom
  ext1
  apply (cancel_epi T.hom).mp
  exact congrArg Over.Hom.left (h.trans (comp_one (toBase T)).symm)

theorem freeFiniteQuotients.separable [IsAlgClosed k] (q : freeFiniteQuotients k) :
    separableQuotients k := by
  intro Y _ _ _ _ H fin
  let d : H → (Y ⟶ Y) := fun g => rightTranslate (H.subtype g)
  have one : d 1 = 𝟙 Y := translate_one
  have comp (g h : H) : d (g*h) = d g ≫ d h := translate_mul _ _
  have free (T : Over S) [Nonempty T.left] (x : T ⟶ Y) (g : H)
      (e : x ≫ d g = x) : g = 1 := Subtype.ext (translate_free T x g.val e)
  obtain ⟨X,f,finite,et,sur,A⟩ := q Y H d one comp free
    (fun y => finite_affine (Y := Y) (fun g => (d g).left y))
  obtain ⟨pr,integ⟩ := OrbitMap.variety f
  obtain ⟨group,hom,ker⟩ := OrbitMap.group_quotient H.subtype f A
  refine ⟨X,group,pr,integ,f,hom,et,sur,ker.trans ?_⟩
  exact H.range_subtype

end
end ACSP.Inversion.ProjectivePair.Cech
