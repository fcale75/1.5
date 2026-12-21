import ACSP.CurveDivisionMap

/-! # Lifting an endomorphism on successive division points to an integral matrix -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {p : ℕ}

namespace DivisionBasis
variable (T : DivisionBasis k p)

variable [hp : Fact p.Prime]
local notation "O" => PadicInt.subring p


open Matrix

theorem integral_lift (f : ℕ → ℤ) (h : ∀ n, (p : ℤ)^n ∣ f (n+1) - f n) :
    ∃ a : ℚ_[p], a ∈ O ∧ ∀ n : ℕ, 1/(p : ℚ_[p])^n * a - (f n : ℚ_[p]) / p^n ∈ O := by
  let u := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p h)
  refine ⟨u.val,u.property,fun n => ?_⟩
  have eq : PadicInt.toZModPow n u = (f n : ZMod (p^n)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p h n
  have zero : PadicInt.toZModPow n (u - (f n : ℤ_[p])) = 0 := by
    rw [map_sub,map_intCast,eq,sub_self]
  have mem := (integral_fraction _ n).mpr zero
  rw [PadicInt.coe_sub,PadicInt.coe_intCast,sub_div] at mem
  rw [div_mul_eq_mul_div,one_mul]
  exact mem

theorem lift_rows [IsAlgClosed k] (odd : Odd p) (g : AddMonoid.End (Points k)) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ_[p], (∀ i j, M i j ∈ O) ∧
      ∀ (n : ℕ) (i : Fin 2), g (T.e n i) = T.point (Pi.single i (1/(p : ℚ_[p])^n) ᵥ* M) := by
  choose z eq comp using T.row odd g
  choose a mem he using fun i j => integral_lift (fun n => z i n j) (comp i j)
  let M := Matrix.of a
  refine ⟨M,mem,fun n i => ?_⟩
  rw [← eq i n,single_vecMul]
  exact (T.point_rep (z := z i n) (n := n) (fun j => he i j n)).symm

end DivisionBasis
end
end ACSP.Inversion.HamiltonCurve
