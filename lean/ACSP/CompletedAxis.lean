import ACSP.CompletedRows
import ACSP.PairUnits

/-! # Compatibility of the two splittings on the last quaternionic coordinate -/
namespace ACSP.Hermitian.QuaternionModel.Place
open NumberField IsDedekindDomain Auxiliary Topology Matrix Module SplitUnitary Sp
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "Kv" => x.prime.adicCompletion F
local notation "ι" => algebraMap F (x.prime.adicCompletion F)

variable (d : Fin 3 → Fˣ)
local notation "d₀" => localDiagonal d x.σ
local notation "d₁" => localDiagonal d (algebraMap F (x.prime.adicCompletion F))
local notation "R" => x.completedRows d
local notation "Q" => B.localModel (algebraMap F (x.prime.adicCompletion F))

def completedLine : unitary (B.completed x.prime) ≃* SpecialLinearGroup (Fin 2) ℚ_[p] :=
  pairEquiv x.completedSplit x.completedSplit_adj (d₀ 2)

def completedUnits : (B.completed x.prime)ˣ ≃ₜ* GL (Fin 2) ℚ_[p] :=
  continuousPairUnits x.completedSplit (d₀ 2) x.continuous_split x.continuous_split_symm

theorem completedUnits_unitary (u : unitary (B.completed x.prime)) :
    x.completedUnits d (Unitary.toUnits u) =
      SpecialLinearGroup.toGL (x.completedLine d u) :=
  pairUnits_unitary x.completedSplit x.completedSplit_adj _ u

theorem completedUnits_det (u : (B.completed x.prime)ˣ) :
    (x.completedUnits d u).val.det = (x.completedSplit u.val).det :=
  pairUnits_det x.completedSplit _ u

theorem completedSplit_scalar (a : Kv) :
    x.completedSplit (algebraMap Kv (B.completed x.prime) a) =
      algebraMap ℚ_[p] (Two ℚ_[p]) (x.field a) := by
  rw [← x.δ.commutes]
  apply congrArg x.δ
  change x.changeField (algebraMap Kv (B.completed x.prime) a) =
    algebraMap ℚ_[p] (B.Local x.σ) (x.field a)
  ext <;> simp [changeField]

theorem det_of_norm (u : (B.completed x.prime)ˣ) (a : Kv)
    (h : algebraMap Kv (B.completed x.prime) a = u.val * star u.val) :
    a = x.field.symm (x.completedUnits d u).val.det := by
  apply x.field.injective
  rw [RingEquiv.apply_symm_apply,x.completedUnits_det]
  have e := congrArg x.completedSplit h
  rw [x.completedSplit_scalar,map_mul,x.completedSplit_adj,mul_adjugate,Algebra.algebraMap_eq_smul_one] at e
  simpa using congrArg (fun m : Two ℚ_[p] => m 0 0) e

theorem completedPair (z : Fin 3 → B.completed x.prime) (r : Fin 2) (j : Fin 3) :
    pairAt j ((R).rows z r) = scaledRow (d₀ j) (x.completedSplit (z j)) r := by
  change pairAt j (row x.completedSplit (Pi.basisFun (B.completed x.prime) (Fin 3))
    (gramMatrix d₀) z r) = _
  unfold pairAt
  rw [row_left,row_right]
  rfl

theorem completed_axis (u : unitary (B.completed x.prime)) :
    (R).equiv (x.axisSL d (x.completedLine d u)) = (Q).axis d₁ 2 u := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  apply (R).rows.injective
  funext r
  have eq (j : Fin 3) :
      pairAt j ((R).rows (((R).action (x.axisSL d (x.completedLine d u))).val z) r) =
        pairAt j ((R).rows (((Q).axis d₁ 2 u).val z) r) := by
    rw [RowModel.action_rows,x.axis_pair,x.completedPair,x.completedPair,axis_apply]
    by_cases h : j = 2
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,map_mul]
      exact pair_action x.completedSplit x.completedSplit_adj _ _ _ _
    rw [ite_eq_right h,ite_eq_right h]
  funext l
  cases l with
  | inl j => exact congrFun (eq j) 0
  | inr j => exact congrFun (eq j) 1

end
end ACSP.Hermitian.QuaternionModel.Place
