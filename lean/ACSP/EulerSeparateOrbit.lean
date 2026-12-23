import ACSP.EulerDeckDegree
import ACSP.LineRationalValue

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap ACSP.TwoLines.FiniteKernel
open FiniteDegree
noncomputable section
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem separate_points {Z : Scheme.{0}} {G : Type} [Finite G] {V : Z.Opens}
    (aff : IsAffineOpen V) (x : G → Z) (inj : Function.Injective x)
    (cl : ∀ g, IsClosed ({x g} : Set Z)) (mem : ∀ g, x g ∈ V) (i : G) :
    ∃ b : Γ(Z,V), ∀ g, x g ∈ Z.basicOpen b ↔ g = i := by
  let W : Set Z := ⋃ g : {g : G // g ≠ i}, {x g.val}
  have c : IsClosed W := isClosed_iUnion_of_finite fun g => cl g.val
  let D : Z.Opens := ⟨Wᶜ,c.isOpen_compl⟩
  have h : x i ∈ D := by
    intro hi
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hi
    exact g.property (inj (show x i = x g.val from hg).symm)
  obtain ⟨b,hb,hm⟩ := aff.exists_basicOpen_le (⟨x i,h⟩ : D) (mem i)
  refine ⟨b,fun g => ⟨fun hg => ?_,fun e => e.symm ▸ hm⟩⟩
  by_contra hn
  exact hb hg (Set.mem_iUnion.mpr ⟨⟨g,hn⟩,rfl⟩)

variable [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [IsFinite f.left] [Etale f.left]

theorem separate_orbit {U : Y.left.Opens} (aff : IsAffineOpen U)
    (h : origin (1 : pt ⟶ X).left ∈ f.left ⁻¹ᵁ U) (i : deckSubgroup f) :
    ∃ b : Γ(X.left,f.left ⁻¹ᵁ U), ∀ g : deckSubgroup f,
      RationalValue.value (1 : pt ⟶ X).left h
        (deckRing ((coverTranslations f (Rigidity.fibres f)).over g) U b) = 0 ↔ g ≠ i := by
  have := finiteDeck f
  have : X.left.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
    infer_instance
  let T := coverTranslations f (Rigidity.fibres f)
  let x (g : deckSubgroup f) := origin g.val.left
  have e (g : deckSubgroup f) : T.d g (origin (1 : pt ⟶ X).left) = x g := by
    exact congrArg (fun a : pt ⟶ X => origin a.left)
      ((translate_point 1 g.val).trans (_root_.one_mul _))
  have mem (g : deckSubgroup f) : x g ∈ f.left ⁻¹ᵁ U := by
    rw [← e]
    exact deck_open (T.over g) U h
  have inj : Function.Injective x := by
    intro a b eq
    apply Subtype.ext
    ext1
    exact ext_of_apply_closedPoint_eq X.hom (Over.w _) (Over.w _) eq
  obtain ⟨b,hb⟩ := separate_points (aff.preimage f.left) x inj
    (fun g => closed_origin g.val.left (Over.w _)) mem i
  refine ⟨b,fun g => ?_⟩
  rw [← RationalValue.basic]
  change _ ∉ X.left.basicOpen ((T.d g).appLE _ _ (deck_open (T.over g) U) b) ↔ _
  rw [Scheme.basicOpen_appLE]
  change ¬ (_ ∧ T.d g (origin (1 : pt ⟶ X).left) ∈ X.left.basicOpen b) ↔ _
  rw [e,hb]
  exact not_congr (and_iff_right h)

end
end ACSP.Polarization.Euler
