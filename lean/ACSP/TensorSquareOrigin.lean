import ACSP.NormalizeSymmetry

/-! # Inversion on the square of a symmetric invertible sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}
variable {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ X}

structure TensorSquare (L M : X.Modules) extends SectionProduct L M where
  frames : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ t : Γ(L,U),
    ∀ V : X.Opens, ∀ a : V ≤ U, let y := L.presheaf.map (homOfLE a).op t
      TensorFrame.Generator Γ(X,V) y ∧ TensorFrame.Generator Γ(X,V) (mul V y y)

structure InversionData (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)
    {s : X ⟶ X} (inv : s ≫ s = 𝟙 X) (e : Spec (CommRingCat.of k) ⟶ X) (over : s ≫ p = p) where
  η : M ⟶ (Scheme.Modules.pushforward s).obj M
  lin : Linearized η inv
  D : Atlas X s (origin e)
  chart : SquareChart η D over
  fixedFrame : chart.u = 1
  atOrigin : chart.point ≫ (D.affine (origin e)).fromSpec = e

namespace TensorSquare
variable (T : TensorSquare L M)

include T in
theorem line : LineBundle L := by
  intro x
  obtain ⟨U,h,t,ht⟩ := T.frames x
  refine ⟨U,h,_,(ht U le_rfl).1,fun V a => ?_⟩
  rw [SectionProduct.restrict_twice]
  exact (ht V a).1

theorem square : T.toSectionProduct.IsSquare := by
  intro x
  obtain ⟨U,h,t,ht⟩ := T.frames x
  exact ⟨U,h,fun V a => ⟨_,ht V a⟩⟩

variable {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜]

def inversion [CompactSpace X] [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p] [IsAlgClosed k]
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L) [IsIso α]
    (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]
    (inv : s ≫ s = 𝟙 X) (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e) (over : s ≫ p = p) :
    InversionData p M inv e over := by
  let r := normalize_symmetry α inv rat over T.line
  let β := scalarMap p L r.choose ≫ α
  let H := T.toSectionProduct.at_fixed_point T.square β j inv (fixed_origin e fix)
  let loc := H.choose_spec.2.some
  let d := prescribed e j inv rat fix loc H.choose_spec.1
  let c := fixed_chart e rat fix over r.choose_spec loc d.choose d.choose_spec
  exact ⟨_,T.toSectionProduct.linearized T.square β r.choose_spec,d.choose,
    c.choose,c.choose_spec.2.1,c.choose_spec.2.2⟩

end TensorSquare
end
end ACSP.Inversion.ProjectivePair.Cech
