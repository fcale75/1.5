import ACSP.CurveTranslationLevels
import ACSP.ResidueCharacter

/-! # Pairing a division point with an integral Tate vector

On E[p^n] evaluate the commutator against the n-th component
of the Tate vector. The result is independent of n. Extending the
character from the p-primary subgroup to all points is immaterial,
since every application is on the image of the rational Tate space.
-/
namespace ACSP.Arithmetic.HamiltonSplit.PrimeTate
open Inversion HamiltonCurve Filter Topology
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {p : ℕ} [hp : Fact p.Prime] (T : PrimeTate w p)
local notation "V" => Fin 2 → ℚ_[p]
local notation "O" => PadicInt.subring p

def division (y : V) (n : ℕ) : Points k :=
  T.point (((p : ℚ_[p])^n)⁻¹ • y)

theorem division_step (y : V) (n : ℕ) : p • T.division y (n+1) = T.division y n := by
  rw [division,division,← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],smul_smul,
    pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (Picard.padic_nz p),one_mul]

theorem division_killed {y : V} (hy : IntegralRow O y) (n : ℕ) :
    p^n • T.division y n = 0 := by
  rw [division,← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],smul_smul,Nat.cast_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (Picard.padic_nz p)),one_smul]
  exact (T.kernel _).mpr hy

theorem point_killed (x : V) : ∃ n : ℕ, p^n • T.point x = 0 := by
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i, ‖(p : ℚ_[p])^n * x i‖ < 1 := by
    apply eventually_all.mpr
    intro i
    have lim : Tendsto (fun n : ℕ => (p : ℚ_[p])^n * x i) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (x i)
    exact lim.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨n,?_⟩
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],Nat.cast_pow,T.kernel]
  exact fun i => (hn i).le

theorem range_killed (x : T.point.range) : ∃ n : ℕ, p^n • x.val = 0 := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  exact T.point_killed v

variable [IsAlgClosed k] (D : CurveSections k p) (odd : Odd p)

include odd in
theorem raise_pair {y : V} (hy : IntegralRow O y) {x : Points k}
    {n m : ℕ} (hx : p^n • x = 0) (le : n ≤ m) :
    p^m • x = 0 ∧
    (D.level n).pair x (T.division y n) = (D.level m).pair x (T.division y m) := by
  induction m, le using Nat.le_induction with
  | base => exact ⟨hx,rfl⟩
  | succ m _ ih =>
    refine ⟨CurveSections.up ih.1,ih.2.trans ?_⟩
    rw [← T.division_step y m]
    exact D.step odd ih.1 (T.division_killed hy _)

def valueAt (y : V) (x : T.point.range) : Additive kˣ :=
  let n := (T.range_killed x).choose
  (D.level n).pair x.val (T.division y n)

include odd in
theorem valueAt_eq {y : V} (hy : IntegralRow O y) (x : T.point.range) {n : ℕ}
    (hx : p^n • x.val = 0) :
    T.valueAt D y x = (D.level n).pair x.val (T.division y n) := by
  let m := (T.range_killed x).choose
  exact (T.raise_pair D odd hy (T.range_killed x).choose_spec (le_max_left m n)).2.trans
    (T.raise_pair D odd hy hx (le_max_right m n)).2.symm

def onRange (y : V) (hy : IntegralRow O y) (h : Odd p) :
    T.point.range →+ Additive kˣ where
  toFun := T.valueAt D y
  map_zero' := by
    rw [T.valueAt_eq D h hy 0 (n := 0) (smul_zero _)]
    have e : T.division y 0 = 0 := by simpa using T.division_killed hy 0
    rw [e]
    exact (D.level _).alt (smul_zero _)
  map_add' x z := by
    obtain ⟨n,hn⟩ := T.range_killed x
    obtain ⟨m,hm⟩ := T.range_killed z
    have hx := (T.raise_pair D h hy hn (le_max_left n m)).1
    have hz := (T.raise_pair D h hy hm (le_max_right n m)).1
    have hxz : p^(max n m) • (x+z).val = 0 := by
      rw [AddSubgroup.coe_add,smul_add,hx,hz,zero_add]
    rw [T.valueAt_eq D h hy _ hxz,T.valueAt_eq D h hy x hx,T.valueAt_eq D h hy z hz]
    exact (D.level _).add_left hx hz (T.division_killed hy _)

include odd in
theorem extend_test (y : V) (hy : IntegralRow O y) :
    ∃ f : Points k →+ Additive kˣ, ∀ x : V, ∀ n : ℕ, p^n • T.point x = 0 →
      f (T.point x) = (D.level n).pair (T.point x) (T.division y n) := by
  have := Picard.divisible_units k
  obtain ⟨f,hf⟩ := Module.Injective.out T.point.range.subtype.toIntLinearMap
    (show Function.Injective T.point.range.subtype from Subtype.val_injective)
    (T.onRange D y hy odd).toIntLinearMap
  refine ⟨f.toAddMonoidHom,fun x n hx => ?_⟩
  let u : T.point.range := ⟨T.point x,⟨x,rfl⟩⟩
  exact (hf u).trans (T.valueAt_eq D odd hy u hx)

end
end ACSP.Arithmetic.HamiltonSplit.PrimeTate
