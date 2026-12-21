import ACSP.CechEulerRank
import ACSP.ThetaLift

/-! # Coordinates of a finite polarization kernel -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y)
local notation "K" => equalizer φ (1 : X ⟶ Y)

structure KernelCoordinates where
  R : Type
  [ring : CommRing R]
  [scalar : Algebra k R]
  [finite : FiniteDimensional k R]
  original : base k R ≅ K

namespace KernelCoordinates
attribute [instance] ring scalar finite

def of_finite (fin : IsFinite (K).hom) : KernelCoordinates φ :=
  Classical.choice (by
    obtain ⟨R,cr,al,fd,⟨e⟩⟩ := coordinates (H := K)
    exact ⟨⟨R,e⟩⟩)

variable {φ} (D : KernelCoordinates φ) [IsMonHom φ]

def origin : D.R →ₐ[k] k :=
  (points D.original k).symm (equalizer.lift (1 : base k k ⟶ X)
    (by rw [one_comp,comp_one]))

theorem nontrivial : Nontrivial D.R :=
  domain_nontrivial D.origin (map_zero _) (map_one _)

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (u : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (v : Multiplicative B ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (a : A →+ B) (real : ∀ z, u (.ofAdd z) ≫ φ = v (.ofAdd (a z)))
    (kill : ∀ z, a z = 0 → z = 0)

include real kill in
omit [IsMonHom φ] in
theorem unique_point : Subsingleton (D.R →ₐ[k] k) := by
  let l := kernelLabels (equalizer.ι φ 1) D.original u
  have zero (z) : l z = 0 := kill _ (kernelLabels_killed φ u v a real D.original z)
  exact ⟨fun x y => l.injective ((zero x).trans (zero y).symm)⟩

include real kill in
theorem local_ring [IsAlgClosed k] : IsLocalRing D.R := by
  have := D.nontrivial
  exact local_of_single_point (D.unique_point u v a real kill)

end KernelCoordinates
end
end ACSP.Inversion
