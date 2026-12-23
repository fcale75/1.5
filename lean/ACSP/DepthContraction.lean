import ACSP.DepthPrincipal
import ACSP.Depth

/-! # Powers in a principal subgroup at a possibly ramified prime -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Filter Topology

theorem raise_depth {J : Type} [Fintype J] [DecidableEq J] {a : O} {r : ℕ}
    (dvd : a ∣ (r:O)) (X : Matrix J J O) (m n : ℕ) :
    ∃ Y : Matrix J J O, (1 + a^(m+1) • X)^(r^n) = 1 + a^(m+1+n) • Y := by
  induction n with
  | zero => exact ⟨X,by simp⟩
  | succ n ih =>
    obtain ⟨Z,e⟩ := ih
    obtain ⟨Y,d⟩ := ACSP.Depth.power (a^(m+1+n)) Z r
    obtain ⟨b,h⟩ := dvd
    refine ⟨b • Z + a^(m+n) • Y,?_⟩
    rw [pow_succ r,pow_mul,e,d,h,← Nat.add_assoc (m+1) n 1,pow_succ a (m+1+n),
      mul_smul (a^(m+1+n)) a,smul_add a,
      ← mul_smul a b,← mul_smul a (a^(m+n)),← pow_succ',show m+n+1=m+1+n by omega]

theorem principal_limit (int : Integral O) {a : O} {r m : ℕ}
    (dvd : a ∣ (r:O)) (small : ‖a.val‖ < 1) {g : GroupSp I P}
    (h : Principal O (a.val^(m+1)) g) :
    Tendsto (fun n : ℕ => g^(r^n)) atTop (𝓝 1) := by
  choose f hf eq using h
  let X : Matrix (I ⊕ I) (I ⊕ I) O := Matrix.of fun i j => ⟨_,hf i j⟩
  have e : g.val = O.subtype.mapMatrix (1 + a^(m+1) • X) := by
    rw [map_add,map_one,← sub_eq_iff_eq_add']
    ext i j
    exact (eq i j).trans (by simp [RingHom.mapMatrix_apply,X])
  rw [tendsto_subtype_rng]
  have val (n : ℕ) : (g^n).val = g.val^n :=
    _root_.map_pow (symplecticGroup I P).subtype g n
  simp only [val]
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => norm_nonneg _) ?_
  intro n
  obtain ⟨Y,d⟩ := raise_depth dvd X m n
  change ‖(g.val^(r^n) - 1) i j‖ ≤ ‖a.val‖^n
  rw [e,← map_pow,d,map_add,map_one,add_sub_cancel_left]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,map_pow,Subring.subtype_apply,norm_mul,norm_pow]
  exact le_trans (mul_le_of_le_one_right (by positivity) (int.bounded _ (Y i j).property))
    (pow_le_pow_of_le_one (norm_nonneg _) small.le (Nat.le_add_left _ _))

end
end ACSP.Sp.Parameter.Depth
