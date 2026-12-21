import ACSP.OddProductComplete
import ACSP.CechSliceDetection

/-! # Vanishing of sections on the full quotient from the complement -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [IsAlgClosed k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left]
    [IsCommMonObj X]
    {u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {inc₁ : P →+ G} {i : Y ⟶ X} [IsMonHom i]
    {L : X.left.Modules} {N : Y.left.Modules}

theorem SliceBundle.no_full_sections (S : SliceBundle u inc₁ i L N)
    (line : locallyFreeOne L) (p : X ⟶ Y) (e : AddMonoid.End G)
    (proj : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (onto : ∀ z, ∃ x, inc₁ x = e z) (j : OddIndex)
    (vanish : Subsingleton Γ(bundle N j,⊤)) : Subsingleton Γ(bundle L j,⊤) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  have hL := free_bundle L line j
  have hN := free_bundle N S.line j
  refine ⟨fun v w => sub_eq_zero.mp ?_⟩
  apply closed_detection hL
  intro x hx cl gen
  obtain ⟨t,y,rfl⟩ := slice_cover u inc₁ i p e proj onto x cl
  have z := (alongSection_near (S.atLevel t j) (line_of_free hL) y hx _).mpr gen
  have eq : (alongSection (S.atLevel t j)).app ⊤ (v - w) = 0 := vanish.elim _ _
  apply zero_not_generator hN y (U := ⊤) (by trivial)
  exact (congrArg (fun s : Γ(bundle N j,⊤) => GeneratesNear (bundle N j) y s) eq).mp z

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
