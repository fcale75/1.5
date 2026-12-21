import ACSP.ThetaPolarizationLabels
import ACSP.HamiltonCechData

/-! # Kernel labels and dimensions at all odd levels -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {X Y H K : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [GrpObj H] (φ : X ⟶ Y) [IsMonHom φ]
    (i : K ⟶ X) [Mono i] (e₀ : base k R ≅ K)
    {A : Type} [AddCommGroup A]
    (u : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))


variable {B : Type} [AddCommGroup B]
    (v : Multiplicative B ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (a : A →+ B) (real : ∀ z, u (.ofAdd z) ≫ φ = v (.ofAdd (a z)))
    (e : base k R ≅ equalizer φ (1 : X ⟶ Y))

omit [IsCommMonObj X] [IsMonHom φ] in
include real in
theorem kernelLabels_killed (x : R →ₐ[k] k) :
    a (kernelLabels (equalizer.ι φ 1) e u x) = 0 := by
  let y := kernelLabels (equalizer.ι φ 1) e u x
  have h : (parameterPoint k).hom ≫ u (.ofAdd y) = points e k x ≫ equalizer.ι φ 1 :=
    (affineLabels u).apply_symm_apply _
  have z : (parameterPoint k).hom ≫ v (.ofAdd (a y)) = 1 := by
    rw [← real,← Category.assoc,h,Category.assoc,equalizer.condition,comp_one,comp_one]
  have t : v (.ofAdd (a y)) = v (.ofAdd 0) := by
    apply (cancel_epi (parameterPoint k).hom).mp
    rw [z,ofAdd_zero,map_one,comp_one]
  exact Multiplicative.ofAdd.injective (v.injective t)

open ACSP.Arithmetic.HamiltonSplit ProjectivePair.Cech
variable [CharP k 2] {L : X.left.Modules} (G : CechData X L)

local notation "W" => OddCohomology.H G.cover L

/-- The numerical input on the actual finite subgroup schemes.
At each level the dimension squared is the length of the kernel. -/
def FinitePolarizationRanks : Prop :=
  ∀ j : OddIndex, FiniteDimensional k (W j) ∧
    ∃ (T : Over (Spec (CommRingCat.of k))) (_ : GrpObj T) (b : T ⟶ X),
      Mono b ∧ IsMonHom b ∧ IsFinite T.hom ∧ b ≫ (φ^(j.n^2)) = 1 ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] [FiniteDimensional k S],
        Nonempty (base k S ≅ T) → (Module.finrank k (W j))^2 = Module.finrank k S

theorem degrees_of_polarization (r : FinitePolarizationRanks φ G) :
    G.degrees (kernelLabels (equalizer.ι φ 1) e u) := by
  intro j
  obtain ⟨fin,T,_,b,_,_,_,kill,rr⟩ := r j
  exact ⟨fin,KernelDegree.of_polarization φ u e b kill rr⟩

end
end ACSP.Inversion
