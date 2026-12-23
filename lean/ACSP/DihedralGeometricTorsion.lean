import ACSP.DihedralKernelLength
import ACSP.DihedralTorsionLabels

/-! # Torsion counts for the product model and the auxiliary point of order two -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k D O C : Type} [Field k] [DivisionRing D] [StarRing D]
    [Ring O] [StarRing O] [AddCommGroup C] {incl : OrderEmbedding O D} {m : ℕ}
    {B : PicardAction incl (Fin 3 ⊕ Fin m) C} (R : EllipticRows B)
    (U : PullbackSpaces B k) (d : AbelianInvariants k)
namespace ProductModel
variable {R U d} (G : ProductModel R U d)
local notation "J" => Fin 3 ⊕ Fin m
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {Y : Type} [AddCommGroup Y] {n : ℕ}

namespace Torsion
variable {G} (e : G.Torsion n Y)

def equivalence : Y ≃ {x : pt ⟶ G.E // x^n = 1} :=
  Equiv.ofBijective (fun y => ⟨e.point (.ofAdd y),(e.image _).mpr ⟨_,rfl⟩⟩) (by
    refine ⟨fun x y h => Multiplicative.ofAdd.injective (e.injective (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (e.image x).mp hx
    exact ⟨y.toAdd,rfl⟩)

include e in
theorem card [IsAlgClosed k] (law : AbelianLaws d) (unit : (n : k) ≠ 0) : Nat.card Y = n^2 :=
  (Nat.card_congr e.equivalence).trans (torsion_count law G.one unit)

end Torsion
end ProductModel

variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] [IsAlgClosed k]
    [NeZero (2:k)] {d : AbelianInvariants k}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem nonzero_two (law : AbelianLaws d) (one : d.dim E = 1) :
    ∃ t : pt ⟶ E, t ≠ 1 ∧ t^2 = 1 := by
  let Z := {x : pt ⟶ E // x^2 = 1}
  have count : Nat.card Z = 2^2 := torsion_count law one (by simpa using NeZero.ne (2:k))
  have : Nontrivial Z := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    have u := Nat.card_of_subsingleton (⟨1,one_pow 2⟩ : Z)
    exact (by decide : (1:ℕ) ≠ 2^2) (u.symm.trans count)
  obtain ⟨t,ne⟩ := exists_ne (⟨1,one_pow 2⟩ : Z)
  exact ⟨t.val,fun h => ne (Subtype.ext h),t.property⟩

end
end ACSP.Arithmetic.Dihedral
