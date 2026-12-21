import ACSP.DivisionScalars
import ACSP.DivisionSquares

/-! # The residue image of the norm-one group and the kernel of reduction -/
namespace ACSP.OddDivision
open Filter Topology
noncomputable section
variable {A : Type} [NormedDivisionRing A] [IsUltrametricDist A]

open Hermitian IsLocalRing
variable {K k : Type} [NontriviallyNormedField K] [CharZero K] [Field k]
    [StarRing A] [NormedStarGroup A] [NormedAlgebra K A]
    (C : QuaternionModel K A) {O : Subring K} [IsLocalRing O]
    (mem : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1) (small : ∀ x : O, residue O x = 0 ↔ ‖x.val‖ < 1)
    (π : order A →+* k) (ker : ∀ x : order A, π x = 0 ↔ ‖x.val‖ < 1)

def redUnits : unitary A →* kˣ :=
  (π.toMonoidHom.comp integralValue).toHomUnits

include C mem small ker in
theorem red_exponent [Fintype (ResidueField O)] [CharP (ResidueField O) 2]
    {f : ℕ} (card : Fintype.card (ResidueField O) = 2^f) (z : (redUnits π).range) :
    z ^ (2^f+1) = 1 := by
  obtain ⟨g,rfl⟩ := (redUnits π).rangeRestrict_surjective z
  apply Subtype.ext
  apply Units.ext
  change π (integralValue g) ^ (2^f+1) = 1
  refine residue_power (residueScalar mem small π ker) card (y := π (integralValue g⁻¹))
    ?_ (trace_scalar C mem small π ker g) (fixed_residue C mem small π ker g)
  rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]

include ker in
theorem red_limit (two : ‖(2:A)‖ < 1) (g : unitary A)
    (hg : g ∈ (redUnits π).rangeRestrict.ker) :
    Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1) := by
  have h : π (integralValue g) = 1 :=
    congrArg (fun z : (redUnits π).range => z.val.val) (MonoidHom.mem_ker.mp hg)
  have small := (ker (integralValue g - 1)).mp (by rw [map_sub,h,map_one,sub_self])
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  exact square_limit two g.val small

end
end ACSP.OddDivision

