import ACSP.CechSectionSquare
import ACSP.LineClosedDetection

/-! # Equality of maps by restriction to slices through all closed points -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

open LocalFrameMap
variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]
    (line : locallyFreeOne L) (free : locallyFreeOne M)
    {I : Type} (d : I → (Y ⟶ X)) (i : ∀ t, (pullback (d t)).obj L ≅ M)
    (cover : ∀ x : X, IsClosed ({x} : Set X) → ∃ t y, d t y = x)

include cover line free in
theorem detect_slices {π : X ⟶ Y} {v : Y ⟶ Y}
    (u : ∀ t, d t ≫ π = v)
    (m n : M ⟶ (pushforward π).obj L)
    (eq : ∀ t, chain (u t) m (alongSection (i t)) =
      chain (u t) n (alongSection (i t))) : m = n := by
  ext U b
  apply sub_eq_zero.mp
  apply closed_detection line (U := π ⁻¹ᵁ U)
  intro x hx cl gen
  obtain ⟨t,y,rfl⟩ := cover x cl
  have z := (alongSection_near (i t) (line_of_free line) y hx _).mpr gen
  have a := eq t
  unfold chain at a
  rw [← Category.assoc,← Category.assoc] at a
  have h := (cancel_mono ((combineImages π (u t)).hom.app M)).mp a
  have w : (alongSection (i t)).app (π ⁻¹ᵁ U) (m.app U b) =
      (alongSection (i t)).app (π ⁻¹ᵁ U) (n.app U b) :=
    congrArg (fun f => Scheme.Modules.Hom.app f U b) h
  let F := ((alongSection (i t)).app (π ⁻¹ᵁ U)).hom
  have hz : F (m.app U b - n.app U b) = 0 :=
    (map_sub F _ _).trans (sub_eq_zero.mpr w)
  apply zero_not_generator free y (U := (d t) ⁻¹ᵁ (π ⁻¹ᵁ U)) hx
  exact (congrArg (fun s : Γ(M,(d t) ⁻¹ᵁ (π ⁻¹ᵁ U)) => GeneratesNear M y s) hz).mp z

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain

