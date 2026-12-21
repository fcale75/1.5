import ACSP.DualIntegralMap
import ACSP.CurveLineField
import ACSP.RationalPolarization

/-! # The return isogeny on rational Tate vectors

The chosen map back from the quotient was specified by its composite
in only one direction. On the image of a rational Tate module the
other composite follows by divisibility and the exponent of the kernel.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open Matrix HamiltonCurve CurvePlane SplitUnitary
open Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical Quaternion
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {w : Omega k}
    {P : TatePower F I k (I × J)} (q : TateQuotient P X)
namespace PrimeTate
local notation "m" => P.index

theorem return_divisible {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →+ (I × J → Points k)) (x : V) :
    q.isogeny.toPower (q.φ (f x)) = (m*m) • f x := by
  let n := m*m
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (OddIndex.nz ⟨n,q.isogeny.odd⟩)
  let y := (n : ℚ)⁻¹ • x
  have hy : n • y = x := by rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ nz]
  have z : q.isogeny.toPower (q.φ (f y)) - n • f y ∈ q.φ.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_nsmul]
    exact sub_eq_zero.mpr (q.isogeny.composite _)
  rw [q.ker] at z
  have t : n • (q.isogeny.toPower (q.φ (f y)) - n • f y) = 0 :=
    P.bounds.choose_spec.killed z
  rw [smul_sub,← map_nsmul,← map_nsmul,← map_nsmul,hy] at t
  exact sub_eq_zero.mp t

theorem return_column {p : ℕ} [Fact p.Prime] (L : PrimeTate w p)
    (x : I × J → Fin 2 → ℚ_[p]) (j : I × J) :
    q.isogeny.toPower (quotientPoint L q x) j = L.point (m • x j) := by
  let f : (I × J → Fin 2 → ℚ_[p]) →+ (I × J → Points k) :=
    { toFun := fun y i => L.point (y i)
      map_zero' := by ext i; exact map_zero _
      map_add' := fun v y => funext fun i => map_add L.point _ _ }
  have nz : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (OddIndex.nz ⟨m,P.bounds.choose_spec.odd⟩)
  have h := congrFun (return_divisible q f ((m : ℚ)⁻¹ • x)) j
  change q.isogeny.toPower (quotientPoint L q x) j =
    (m*m) • L.point ((m : ℚ)⁻¹ • x j) at h
  have e : m • ((m : ℚ)⁻¹ • x j) = x j := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ nz]
  rw [h,mul_smul,← map_nsmul,e,map_nsmul]

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
