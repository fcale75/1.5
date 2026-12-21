import ACSP.RootGeneration
import ACSP.SingleFactorApprox

/-!
# Obtaining a split special linear group supported at one place

For each pair of axes meeting a distinguished one, use two rational
elements. The diagonal is bounded at every other place. The rotation
is bounded everywhere and every positive power moves the second axis.
-/
namespace ACSP.Arithmetic.SingleFactor
open Topology Matrix Matrix.SpecialLinearGroup SplitSL
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {i j : I} {p : ℕ} [Fact p.Prime]
    {ι : Type} {L : LocalGroups ι} {v : ι}
    (H : Subgroup L.H) (e : SpecialLinearGroup I ℚ_[p] →* L.G v)

theorem diag_power {P : Type} [Field P] (h : i ≠ j) (t : P) (nt : t ≠ 0) (n : ℕ) :
    (diag2n h t nt)^n = diag2n h (t^n) (pow_ne_zero n nt) := by
  induction n with
  | zero =>
    apply Subtype.ext
    rw [pow_zero,coe_one,diag2n_coe]
    simp [diagonal_one]
  | succ n ih =>
    rw [pow_succ,ih]
    apply Subtype.ext
    rw [coe_mul,diag2n_coe,diag2n_coe,diag2n_coe,diagonal_mul_diagonal]
    congr 1
    funext k
    split_ifs <;> simp [pow_succ]
    exact mul_comm _ _

def Scaling (h : i ≠ j) : Prop :=
  ∃ (g : L.H) (_ : g ∈ H) (t : ℚ_[p]) (nt : t ≠ 0), 1 < ‖t‖ ∧
    (L.factor v).proj g = e (diag2n h t nt) ∧
    ∀ w, w ≠ v → InCompact (fun n : ℕ => g w ^ n)

def Rotations (i j : I) : Prop :=
  ∃ (g : L.H) (_ : g ∈ H) (x : SpecialLinearGroup I ℚ_[p]),
    (L.factor v).proj g = e x ∧ (∀ w, InCompact (fun n : ℕ => g w ^ n)) ∧
    ∀ n : ℕ, 0 < n → ∃ a b c, b ≠ 0 ∧ (x^n).val = pairBlock i j a b c

theorem arbitrarily_small (emb : IsInducing e) (U : OpenSubgroup L.H)
    (h : i ≠ j) (rot : Rotations H e i j) :
    blocksNear (atLevel H e U).topologicalClosure i j := by
  obtain ⟨g,hg,x,eq,cp,block⟩ := rot
  intro W hw
  let f (y : SpecialLinearGroup I ℚ_[p]) := (y.val i i,y.val i j,y.val j i)
  have cf : Continuous f := (continuous_subtype_val.matrix_elem _ _).prodMk
    ((continuous_subtype_val.matrix_elem _ _).prodMk (continuous_subtype_val.matrix_elem _ _))
  have one : f 1 = (1,0,0) := by simp [f,one_apply,h,h.symm]
  have near : f ⁻¹' W ∈ 𝓝 1 := cf.continuousAt (by rwa [one])
  obtain ⟨n,hn,small,mem⟩ := recurrent_level H e U emb hg cp eq near
  obtain ⟨a,b,c,nz,val⟩ := block n hn
  refine ⟨a,b,c,?_,nz,_,(atLevel H e U).le_topologicalClosure mem,val⟩
  have read : f (x^n) = (a,b,c) := by
    simp [f,val,pairBlock,one_apply,h,h.symm]
  rw [← read]
  exact small

theorem support [Nontrivial I] (emb : IsInducing e) (k : I)
    (sc : ∀ i j : I, ∀ h : i ≠ j, i = k ∨ j = k → Scaling H e h)
    (rot : ∀ i j : I, i ≠ j → i = k ∨ j = k → Rotations H e i j)
    (x : SpecialLinearGroup I ℚ_[p]) : (L.factor v).incl (e x) ∈ H.topologicalClosure := by
  refine approximate H e emb.continuous (fun U => through_axis _ k ?_) x
  intro i j h axis a
  obtain ⟨g,hg,t,nt,large,eq,cp⟩ := sc i j h axis
  obtain ⟨n,hn,mem⟩ := power_level H e U hg cp eq
  rw [diag_power] at mem
  have gt : 1 < ‖t^n‖ := by rw [norm_pow]; exact one_lt_pow₀ large hn.ne'
  exact all_root h _ (atLevel H e U).isClosed_topologicalClosure
    ((atLevel H e U).le_topologicalClosure mem) gt
    (arbitrarily_small H e emb U h (rot i j h axis)) a

end
end ACSP.Arithmetic.SingleFactor
