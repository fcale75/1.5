import ACSP.DihedralUnramifiedCount
import ACSP.DihedralTorsionUnramified
import ACSP.ThetaPolarizationLabels
import ACSP.DegreeOfPowerProduct

/-! # From the length of the kernel to the number of torsion points -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion SquareZero ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 2000000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] {n : ℕ}
    (e : ACSP.TwoLines.FiniteKernel.base k R ≅ equalizer ((𝟙 E)^n) (1 : E ⟶ E))
local notation "K" => equalizer ((𝟙 E)^n) (1 : E ⟶ E)
local notation "inc" => equalizer.ι ((𝟙 E)^n) (1 : E ⟶ E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open ProjectivePair.Cech LocalFrameMap

def multiplicationFiber (E : Over (Spec (CommRingCat.of k))) [GrpObj E] (n : ℕ) :
    (pt ⟶ equalizer ((𝟙 E)^n) (1 : E ⟶ E)) ≃ {z : pt ⟶ E // z^n = 1} where
  toFun x := ⟨x ≫ equalizer.ι _ _,kernel_killed x⟩
  invFun z := equalizer.lift z.val (by rw [comp_pow,Category.comp_id,z.property,comp_one])
  left_inv x := (cancel_mono (equalizer.ι _ _)).mp (equalizer.lift_ι _ _)
  right_inv z := Subtype.ext (equalizer.lift_ι _ _)

def kernel_points :
    (R →ₐ[k] k) ≃ {z : pt ⟶ E // z^n = 1} :=
  ((points e k).trans ((parameterPoint k).homCongr (Iso.refl _))).trans (multiplicationFiber E n)

variable [IsAlgClosed k] [IsCommMonObj E] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {D : AbelianInvariants k} (law : AbelianLaws D) (one : D.dim E = 1)

include law one in
theorem torsion_count (unit : (n : k) ≠ 0) :
    Nat.card {z : pt ⟶ E // z^n = 1} = n^2 := by
  have deg := law.curve E one (n:ℤ)
  rw [zpow_natCast,← Nat.cast_pow] at deg
  have eq : D.degree ((𝟙 E)^n) = n^2 := by exact_mod_cast deg
  have nz : D.degree ((𝟙 E)^n) ≠ 0 := by
    rw [eq]
    exact pow_ne_zero _ (fun h => unit (by rw [h,Nat.cast_zero]))
  obtain ⟨fin,len⟩ := law.degrees.length (X := E) (Y := E) rfl _ (power_hom n) nz
  obtain ⟨S,_,_,_,⟨u⟩⟩ := coordinates (R := k) (H := K)
  have := torsion_unramified u unit
  have size := len S ⟨u⟩
  dsimp only at size
  rw [eq] at size
  rw [← Nat.card_congr (kernel_points u),unramified_count]
  exact_mod_cast size.symm

end
end ACSP.Arithmetic.Dihedral
