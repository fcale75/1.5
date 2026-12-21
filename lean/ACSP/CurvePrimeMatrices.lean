import ACSP.CurveRowTransform

/-! # The two matrices on the elliptic curve Tate space satisfy the integral quaternion relations -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

open Matrix HamiltonCurve CurvePlane SplitUnitary
open scoped Quaternion
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {ha : B.a = -1} {hb : B.b = -1}

open scoped Matrix
namespace PrimeTate
variable {p : ℕ} [hp : Fact p.Prime] (T : PrimeTate w p)


theorem separate {A B : Two ℚ_[p]}
    (h : ∀ y, T.point (y ᵥ* A) = T.point (y ᵥ* B)) : A = B := by
  ext i j
  by_contra ne
  let a := (p : ℚ_[p])⁻¹ / (A i j - B i j)
  have z := h (Pi.single i a)
  rw [← sub_eq_zero,← map_sub,T.kernel] at z
  have u := z j
  simp only [single_vecMul,Matrix.row,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at u
  rw [← mul_sub,show a * (A i j - B i j) = _ from div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at u
  have lim : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := u
  have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr nz)] at lim
  exact (Padic.norm_p_lt_one (p := p)).not_ge lim

theorem preserves {A : Two ℚ_[p]} {g : AddMonoid.End (Points k)}
    (h : ∀ y, g (T.point y) = T.point (y ᵥ* A)) :
    RowPair.Integral (PadicInt.subring p) A := by
  intro i j
  have e : T.point (Pi.single i 1) = 0 := (T.kernel _).mpr (fun r => by
    by_cases h : r = i
    · subst r; simp
    · simp [Pi.single_eq_of_ne h])
  have z := h (Pi.single i 1)
  rw [e,map_zero,eq_comm,T.kernel] at z
  simpa only [single_vecMul,Matrix.row,one_smul] using z j

theorem relations : RowPair.Relations T.M T.N := by
  constructor
  · apply T.separate
    intro y
    rw [← vecMul_vecMul,← T.left,← T.left,vecMul_neg,vecMul_one,map_neg]
    exact DFunLike.congr_fun w.left.square (T.point y)
  · apply T.separate
    intro y
    rw [← vecMul_vecMul,← T.right,← T.right,vecMul_neg,vecMul_one,map_neg]
    exact DFunLike.congr_fun w.right.square (T.point y)
  · apply T.separate
    intro y
    rw [← vecMul_vecMul,← T.left,← T.right,vecMul_neg,← vecMul_vecMul,
      map_neg,← T.right,← T.left]
    exact DFunLike.congr_fun (w.right.anticommute w.left (by rw [add_comm]; exact w.pair))
      (T.point y)

end PrimeTate

end
end ACSP.Arithmetic.HamiltonSplit

