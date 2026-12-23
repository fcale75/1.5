import ACSP.OddTowerExchange
import ACSP.OddTowerCharacters
import Mathlib.Tactic.LinearCombination

/-!
# A coordinate Weyl element preserves the slices transverse to it

If a vector has a frequency c u uᵀ with uᵢ nonzero, its transform in
coordinate j retains the character at i. Extension and the rank bound
give a frequency c v vᵀ with vᵢ = uᵢ. This uses no Fourier formula.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) {i j : I}

omit [DecidableEq I] in
theorem factor_at {c b : P} (nc : c ≠ 0) (nb : b ≠ 0) {M : Matrix I I P}
    (sym : M.IsSymm) (rank : M.rank ≤ 1) (diag : M i i = c*b*b) :
    ∃ v : (I → P), v i = b ∧ M = point c v := by
  let v := fun j => M j i / (c*b)
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [diag,mul_comm (c*b),mul_div_cancel_right₀ _ (mul_ne_zero nc nb)]
  · ext r s
    change M r s = c * (M r i / (c*b)) * (M s i / (c*b))
    have e := minor rank r s i i
    rw [diag,sym.apply s i] at e
    field_simp
    linear_combination e

theorem central_value (M : Matrix I I P) (i : I) (a : P) :
    traceChar add M (centerMap P i (Multiplicative.ofAdd a)) = ψ (a * M i i) := by
  change ψ (trace (M * single i i a)) = _
  rw [trace_mul_comm,trace_single_mul,smul_eq_mul]

variable [IsAlgClosed k]

theorem exchange_frequency (nt : ∃ y, ψ y ≠ 1)
    (per : LocalPeriods (ρ.comp (N I P).subtype))
    (low : Low (ρ.comp (N I P).subtype) (pairing (I := I) add))
    (h : i ≠ j) {c : P} (nc : c ≠ 0) {u : (I → P)} (ni : u i ≠ 0)
    {x : V} (occ : frequency add ρ (point c u) x) :
    ∃ v : (I → P), v i = u i ∧ frequency add ρ (point c v) (ρ (exchange P j) x) := by
  let μ := ρ.comp (N I P).subtype
  let χ := traceChar add (point c u)
  let w := exchange P j
  obtain ⟨l,nz,eq⟩ := (functional μ χ x).mp occ
  have central : Occurs (μ.comp (centerMap P i)) (χ.comp (centerMap P i)) (ρ w x) := by
    apply (functional _ _ _).mpr
    refine ⟨l.comp (ρ w⁻¹).toLinearMap,?_,?_⟩
    · change l (ρ w⁻¹ (ρ w x)) ≠ 0
      rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]
      exact nz
    intro a y
    change l (ρ w⁻¹ (ρ (centerMap P i a).val y)) = (χ _ : k) * l (ρ w⁻¹ y)
    have comm : Commute w⁻¹ (centerMap P i a).val := (exchange_center h a).inv_left
    rw [← LinearEquiv.mul_apply,← map_mul,comm.eq,map_mul,LinearEquiv.mul_apply]
    exact eq (centerMap P i a) (ρ w⁻¹ y)
  obtain ⟨ξ,same,det⟩ := Frequency.extend μ (fun a b => (commute a b).map μ)
    per (centerMap P i) _ _ central
  obtain ⟨M,sym,rank,rfl⟩ := low _ _ det
  have diag : M i i = c * u i * u i := by
    apply Shear.pair_separates add nt
    intro a
    rw [← central_value add M]
    exact (DFunLike.congr_fun same (Multiplicative.ofAdd a)).trans
      (central_value add (point c u) i a)
  obtain ⟨v,hv,rfl⟩ := factor_at nc ni sym rank diag
  exact ⟨v,hv,det⟩

/-- A failure of a period produces a frequency of one fixed transform
of x. Its j-th coordinate is detected by the translation distance alone. -/
theorem period_witness (nt : ∃ y, ψ y ≠ 1)
    (per : LocalPeriods (ρ.comp (N I P).subtype))
    (low : Low (ρ.comp (N I P).subtype) (pairing (I := I) add))
    (h : i ≠ j) {c : P} (nc : c ≠ 0) {u : (I → P)} (ni : u i ≠ 0)
    (s : P) (x : V) (moved : frequency add ρ (point c u) (ρ (levi (shift h s)) x - x)) :
    ∃ v : (I → P), v ≠ 0 ∧ frequency add ρ (point c v) (ρ (exchange P j) x) ∧
      ψ ((s * u i) * (2 * c * v j)) ≠ 1 := by
  obtain ⟨v,hv,det⟩ := exchange_frequency add ρ nt per low h nc ni moved
  let y := ρ (exchange P j) x
  let M := point c v
  let B := testRow i j s
  let μ := ρ.comp (N I P).subtype
  rw [map_sub,← LinearEquiv.mul_apply,← map_mul,exchange_shift,map_mul,LinearEquiv.mul_apply] at det
  obtain ⟨l,nz,eq⟩ := (functional μ (traceChar add M) (ρ (upper B (row_symmetric _ _ _)) y - y)).mp det
  have e : l (ρ (upper B (row_symmetric _ _ _)) y) =
      (ψ (trace (M * B)) : k) * l y := eq (n B (row_symmetric _ _ _)) y
  have sym : M.IsSymm := by
    ext a b
    simp only [M,point,transpose_apply,of_apply]
    ring
  have tr : trace (M * B) = s * u i * (2 * c * v j) := by
    rw [show B = testRow i j s from rfl,row_trace sym]
    simp only [M,point,of_apply,hv]
    ring
  refine ⟨v,fun z => ni (hv.symm.trans (congrFun z i)),?_,?_⟩
  · apply (functional μ (traceChar add M) y).mpr
    refine ⟨l,fun z => nz ?_,eq⟩
    rw [map_sub,e,z,mul_zero,sub_self]
  · intro one
    exact nz (by rw [map_sub,e,tr,one,Units.val_one,one_mul,sub_self])

end ACSP.Sp.PlaneTest

