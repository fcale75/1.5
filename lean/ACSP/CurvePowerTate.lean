import ACSP.CurveQuotientRing
import ACSP.HamiltonChosenLevel

/-! # Transporting the integral matrix action from the power of the curve -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}


/-- Compatibility is imposed on the original power, before any quotient.
Only integral matrices and their actions on individual summands occur. -/
def PowerTate (T₀ : TatePower F I k J) (w : Omega k) (S : Choices B d)
    (ρ : G →* Matrix J J Rational) : Prop :=
  ∀ g : G, ∀ (n : ℕ) (u : Matrix J J ℍ[ℤ]), integerMatrix J u = n • ρ g →
    ∀ v : OddPlace F, ∀ y : Vec I (FieldAt v),
    w.powerAction J u (T₀.q (DFinsupp.single v y)) =
      T₀.q (DFinsupp.single v (n • Sp.act ((S.place v).factor.proj ((δ) g)) y))

namespace TateQuotient
variable (D₀ : TateQuotient T₀ X)

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem old_point (v : OddPlace F) (y : Vec I (FieldAt v)) :
    D₀.φ (T₀.q (DFinsupp.single v y)) = D₀.component v (T₀.index • y) := by
  have ne : (T₀.index : ℚ) ≠ 0 := T₀.bounds.choose_spec.nz
  change _ = D₀.φ (T₀.q ((T₀.index : ℚ)⁻¹ • DFinsupp.single v (T₀.index • y)))
  have eq : (DFinsupp.single v (T₀.index • y) : OddVectors F I) =
      T₀.index • DFinsupp.single v y :=
    map_nsmul (DFinsupp.singleAddHom (fun t : OddPlace F => Vec I (FieldAt t)) v) _ _
  rw [eq,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ ne]

omit [Fintype I] [DecidableEq I] in
theorem lift_vector (n : ℕ) (hn : n ≠ 0) (v : OddPlace F) (y : Vec I (FieldAt v)) :
    ∃ z : Vec I (FieldAt v), n • z = y := by
  exact ⟨(n : ℚ)⁻¹ • y,by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]⟩

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (h : PowerTate T₀ w S ρ)

include h in
theorem tate_action (g : G) (n : ℕ) (h₀ : n • ρ g ∈ D₀.integralRing w)
    (v : OddPlace F) (y : Vec I (FieldAt v)) :
    D₀.action w ⟨_,h₀⟩ (D₀.component v y) =
      D₀.component v (n • Sp.act ((S.place v).factor.proj ((δ) g)) y) := by
  have spec : Descends (integerMatrix J) (w.powerAction J) D₀.φ (n • ρ g)
      (D₀.action w ⟨_,h₀⟩) := value_spec ⟨_,h₀⟩
  obtain ⟨m,om,u,eq,e⟩ := spec
  rw [← mul_smul] at eq
  obtain ⟨z,rfl⟩ := lift_vector (m*T₀.index)
    (mul_ne_zero (OddIndex.nz ⟨m,om⟩) (OddIndex.nz ⟨_,T₀.bounds.choose_spec.odd⟩)) v y
  have a := e (T₀.q (DFinsupp.single v z))
  rw [h g _ _ eq,D₀.old_point,D₀.old_point,← map_nsmul,← map_nsmul (D₀.component v)] at a
  rw [mul_smul,← a]
  apply congrArg (D₀.component v)
  unfold Sp.act
  rw [mulVec_smul,mulVec_smul,mul_smul,smul_comm T₀.index m,smul_comm T₀.index n,
    smul_comm n m]

def points {Z : Type} [AddCommGroup Z] [Module k Z] {T : TateLevels F I k Z X}
    (h : PowerTate T₀ w S ρ) (same : T.q = D₀.component) :
    PointAction T S ρ (D₀.integralRing w) where
  ev := D₀.action w
  divide := D₀.factor w
  tate g n hn v y := by rw [same]; exact D₀.tate_action h g n hn v y

end TateQuotient


end
end ACSP.Arithmetic.HamiltonSplit

