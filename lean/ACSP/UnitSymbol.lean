import ACSP.UnitPowers
import ACSP.PadicBimultiplicative
import ACSP.BorelContinuity

/-! # Vanishing of the symbol on two integral units -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I] [DecidableEq I] (i : I)
    [MeasurableSpace (GroupSp I ℚ_[p])] (z : BorelKernel (1 : Unit →* GroupSp I ℚ_[p]))
local notation "S" => symbol i z
local notation "U" => units p
local notation "P" => primeUnit p

theorem symbol_pow (hp : p ≠ 2) (a b : ℚ_[p]ˣ) (m : ℕ) :
    S a (b^m) = m • S a b := by
  induction m with
  | zero => rw [pow_zero,zero_smul,(symbol_normalized i z a).2]
  | succ m ih => rw [pow_succ,symbol_mul_right i z hp,ih,succ_nsmul]

variable [BorelSpace (GroupSp I ℚ_[p])]

theorem unit_continuous (hp : p ≠ 2) (a : ℚ_[p]ˣ) :
    Continuous (fun u => S a (U u)) := by
  let : MeasurableSpace ℤ_[p]ˣ := borel _
  have : BorelSpace ℤ_[p]ˣ := ⟨rfl⟩
  let : MeasurableSpace (ℚ_[p]ˣ × ℚ_[p]ˣ) := borel _
  have : BorelSpace (ℚ_[p]ˣ × ℚ_[p]ˣ) := ⟨rfl⟩
  have ct : Continuous (units p) := Units.continuous_map
    (f := PadicInt.Coe.ringHom.toMonoidHom) continuous_subtype_val
  have pair : Measurable (fun u => (a, U u)) :=
    ((continuous_const (y := a)).prodMk ct).measurable
  have m := (measurable_symbol i z).comp pair
  change Measurable (fun u => S a (U u)) at m
  apply cochain_continuous m (continuous_const (y := (0:Kernel.Circle)))
  intro u v
  rw [map_mul,symbol_mul_right i z hp,sub_self]

theorem units_twice (hp : p ≠ 2) (a b : ℤ_[p]ˣ) :
    S (U a) (U b) + S (U a) (U b) = 0 := by
  obtain ⟨g,hg⟩ := unit_generator hp
  have step (x : ℤ_[p]ˣ) (h : S (U x) (U g) + S (U x) (U g) = 0) (y : ℤ_[p]ˣ) :
      S (U x) (U y) + S (U x) (U y) = 0 := by
    let f := fun v => S (U x) (U v)
    have ct : Continuous f := unit_continuous i z hp _
    apply closed_powers hg («S» := {v | f v + f v = 0})
      (isClosed_eq (ct.add ct) continuous_const) _ y
    intro n
    change S (U x) (U (g^n)) + S (U x) (U (g^n)) = 0
    rw [map_pow,symbol_pow i z hp,← smul_add,h,smul_zero]
  have diag := eq_neg_iff_add_eq_zero.mp (symbol_skew i z hp (U g) (U g))
  apply step a _ b
  rw [symbol_skew i z hp (U a),← neg_add,step g diag a,neg_zero]

theorem unit_square_right (hp : p ≠ 2) (a b : ℤ_[p]ˣ)
    (sq : IsSquare (U b)) : S (U a) (U b) = 0 := by
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp sq
  have nt : ‖t.val‖ = 1 := by
    have h : ‖(U b).val‖ = 1 := PadicInt.isUnit_iff.mp b.isUnit
    rw [ht,Units.val_pow_eq_pow_val,norm_pow] at h
    nlinarith [norm_nonneg t.val]
  let u : ℤ_[p] := ⟨_,nt.le⟩
  have hu : IsUnit u := PadicInt.isUnit_iff.mpr nt
  have eu : U hu.unit = t := Units.ext (by
    change (hu.unit.val : ℚ_[p]) = _
    rw [hu.unit_spec])
  rw [ht,← eu,pow_two,symbol_mul_right i z hp,units_twice i z hp]

theorem unit_equal (hp : p ≠ 2) (a b d : ℤ_[p]ˣ)
    (sq : IsSquare (U b / U d)) : S (U a) (U b) = S (U a) (U d) := by
  rw [← map_div] at sq
  have h := unit_square_right i z hp a _ sq
  calc
    _ = S (U a) (U ((b/d)*d)) := by rw [div_mul_cancel]
    _ = _ := by rw [map_mul,symbol_mul_right i z hp,h,zero_add]

theorem symbol_units (hp : p ≠ 2) (a b : ℤ_[p]ˣ) : S (U a) (U b) = 0 := by
  obtain ⟨u,v,hu,hv,e⟩ := padic_pair hp
  rcases unit_alternative hp u hu a with s|s
  · rw [symbol_skew i z hp,unit_square_right i z hp b a s,neg_zero]
  rcases unit_alternative hp v hv b with t|t
  · exact unit_square_right i z hp a b t
  rw [unit_equal i z hp a b v t,symbol_skew i z hp,unit_equal i z hp v a u s,
    symbol_skew i z hp (U v),symbol_one_sub i z _ _ e,neg_zero,neg_zero]

end
end ACSP.Sp.RankOne

