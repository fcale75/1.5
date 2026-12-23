import ACSP.SnapperDrop
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open scoped ENat
open CategoryTheory.Limits
variable {Z : Scheme.{0}} {U V : Z.Opens} {n : ℕ}

/-- An open covered by n + 1 affine opens. -/
inductive Covered : Z.Opens → ℕ → Prop where
  | single {U : Z.Opens} (a : IsAffineOpen U) : Covered U 0
  | more {U V : Z.Opens} {n : ℕ} (a : IsAffineOpen U) (h : Covered V n) : Covered (U ⊔ V) (n+1)

theorem Covered.inf [IsAffineHom (pullback.diagonal (terminal.from Z))]
    (h : Covered V n) (a : IsAffineOpen U) : Covered (U ⊓ V) n := by
  induction h with
  | single b => exact .single (a.inf b)
  | more b _ ih =>
    rw [inf_sup_left]
    exact .more (a.inf b) ih

variable {k : Type} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem partial_cover (r : ℕ) :
    ∃ U : X.left.Opens, Covered U r ∧
      ∀ x : X.left, x ∉ U → ((r+1 : ℕ) : ℕ∞) ≤ coheight x := by
  induction r with
  | zero =>
    obtain ⟨V,a,h⟩ := raise_coheight (X := X) ⊥ 0 (by simp)
    rw [sup_bot_eq] at h
    exact ⟨V,.single a,h⟩
  | succ r ih =>
    obtain ⟨U,c,h⟩ := ih
    obtain ⟨V,a,t⟩ := raise_coheight (X := X) U (r+1) h
    exact ⟨_,.more a c,t⟩

theorem dimension_cover : Covered (⊤ : X.left.Opens) (FiniteDegree.numericalDimension X) := by
  let d := FiniteDegree.numericalDimension X
  obtain ⟨U,c,h⟩ := partial_cover X d
  have top : U = ⊤ := by
    apply top_unique
    intro x _
    by_contra miss
    have e := coheight_le_krullDim x
    rw [FiniteDegree.dimension_eq X] at e
    have le : coheight x ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp e
    have b : d+1 ≤ d := by exact_mod_cast (h x miss).trans le
    omega
  rwa [top] at c

end
end ACSP.Polarization.Snapper
