import ACSP.CompactGenerationSL
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Producing elementary matrices in a closed subgroup

A diagonal element expands the upper right entry of a two by two
block and contracts the opposite entry. Apply it to blocks tending
to the identity and stop when the expanding entry reaches norm one.
-/
namespace ACSP.SplitSL
open Matrix Matrix.SpecialLinearGroup Topology Filter
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] {i j : I}

section
variable [Field P]

def pairBlock (i j : I) (a b c : P) : Matrix I I P :=
  1 + single i i (a-1) + single j j (a-1) + single i j b + single j i c

theorem pair_unip (h : i ≠ j) (b : P) :
    pairBlock i j 1 b 0 = (SpecialLinearGroup.transvection h b).val := by
  simp [pairBlock, transvection_coe]

private theorem scale_entry (d : I → P) (i j : I) (x y : P)
    (e : d i * x = y * d j) :
    diagonal d * single i j x = single i j y * diagonal d := by
  ext k l
  rw [diagonal_mul,mul_diagonal,single_apply,single_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    exact e
  · rw [mul_zero,zero_mul]

variable (S : Subgroup (SpecialLinearGroup I P)) (h : i ≠ j) {t : P} {nt : t ≠ 0}

theorem scale_pair (hd : diag2n h t nt ∈ S) {a b c : P}
    (hm : pairBlock i j a b c ∈ (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P))) :
    pairBlock i j a (t^2*b) ((t^2)⁻¹*c) ∈ (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P)) := by
  obtain ⟨m,hm,e⟩ := hm
  let D := diag2n h t nt
  refine ⟨D * m * D⁻¹, mul_mem (mul_mem hd hm) (inv_mem hd), ?_⟩
  dsimp only at e ⊢
  have z : D.val * m.val = pairBlock i j a (t^2*b) ((t^2)⁻¹*c) * D.val := by
    unfold D
    rw [e,diag2n_coe]
    simp only [pairBlock,Matrix.mul_add,Matrix.add_mul,one_mul,mul_one]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl (scale_entry _ _ _ _ _ (mul_comm _ _)))
      (scale_entry _ _ _ _ _ (mul_comm _ _))) (scale_entry _ _ _ _ _ ?_))
      (scale_entry _ _ _ _ _ ?_) <;> simp [h.symm] <;> field_simp
  rw [coe_mul,coe_mul,z,Matrix.mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]

theorem scale_pow (hd : diag2n h t nt ∈ S) {a b c : P}
    (hm : pairBlock i j a b c ∈ (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P))) (n : ℕ) :
    pairBlock i j a ((t^2)^n*b) (((t^2)^n)⁻¹*c) ∈
      (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P)) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_inv, mul_assoc]
    exact scale_pair S h hd ih
end

variable [NontriviallyNormedField P]

theorem reach_annulus {q b : P} (hq : 1 < ‖q‖) (nz : b ≠ 0) (sm : ‖b‖ ≤ 1) :
    ∃ n : ℕ, 1 ≤ ‖q^n*b‖ ∧ ‖q^n*b‖ ≤ ‖q‖ ∧ ‖(q^n)⁻¹‖ ≤ 1 := by
  have pb := norm_pos_iff.mpr nz
  obtain ⟨m,h,k⟩ := exists_nat_pow_near (one_le_inv₀ pb |>.mpr sm) hq
  refine ⟨m+1,?_,?_,?_⟩
  · rw [norm_mul,norm_pow]
    exact (inv_lt_iff_one_lt_mul₀ pb |>.mp k).le
  · rw [norm_mul,norm_pow,pow_succ',mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) ((le_div_iff₀ pb).mp (by rwa [one_div]))
  · rw [norm_inv,norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)

omit [Fintype I] in
theorem pair_cont {X : Type} [TopologicalSpace X] (i j : I) {a b c : X → P}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => pairBlock i j (a x) (b x) (c x)) := by
  apply continuous_matrix
  intro k l
  simp only [pairBlock,Matrix.add_apply,single_apply]
  split_ifs <;> fun_prop

variable (S : Subgroup (SpecialLinearGroup I P)) (h : i ≠ j) {t : P} {nt : t ≠ 0}

/-- Arbitrarily small blocks in the subgroup with nonzero (i,j) entry. -/
def blocksNear (i j : I) : Prop :=
  ∀ W ∈ 𝓝 ((1,0,0) : P × P × P), ∃ a b c, (a,b,c) ∈ W ∧ b ≠ 0 ∧
    pairBlock i j a b c ∈ (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P))

theorem one_root [ProperSpace P] (cl : IsClosed (S : Set (SpecialLinearGroup I P)))
    (hd : diag2n h t nt ∈ S) (large : 1 < ‖t‖) (small : blocksNear S i j) :
    ∃ b : P, b ≠ 0 ∧ SpecialLinearGroup.transvection h b ∈ S := by
  by_contra bad
  let K := {x : P | 1 ≤ ‖x‖} ∩ Metric.closedBall 0 ‖t^2‖
  let O := Metric.closedBall (0 : P) 1
  have cp : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  let A := (fun g : SpecialLinearGroup I P => g.val) '' (S : Set (SpecialLinearGroup I P))
  have emb : IsClosedEmbedding (fun g : SpecialLinearGroup I P => g.val) :=
    (isClosed_eq (continuous_id.matrix_det (n := I) (R := P))
      continuous_const).isClosedEmbedding_subtypeVal
  have closed : IsClosed A := emb.isClosedMap _ cl
  let f (z : (P × P) × P × P × P) := pairBlock i j z.2.1 z.1.1 (z.1.2*z.2.2.2)
  have ct : Continuous f := pair_cont _ _ continuous_snd.fst continuous_fst.fst
    (continuous_fst.snd.mul continuous_snd.snd.snd)
  have sub : (K ×ˢ O) ×ˢ {((1,0,0) : P × P × P)} ⊆ (f ⁻¹' A)ᶜ := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨hx,_⟩,rfl⟩ inside
    have nz : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.1)
    change pairBlock i j 1 x (y * 0) ∈ A at inside
    rw [mul_zero,pair_unip h] at inside
    obtain ⟨g,hg,e⟩ := inside
    exact bad ⟨x,nz,by rw [← show g = SpecialLinearGroup.transvection h x from Subtype.ext e]; exact hg⟩
  obtain ⟨_,U,_,op,inside,one,avoid⟩ :=
    generalized_tube_lemma (cp.prod (isCompact_closedBall _ _)) isCompact_singleton
      (closed.preimage ct).isOpen_compl sub
  have nb : {z : P × P × P | ‖z.2.1‖ < 1} ∈ 𝓝 ((1,0,0) : P × P × P) :=
    (isOpen_lt continuous_snd.fst.norm continuous_const).mem_nhds (by simp)
  obtain ⟨a,b,c,⟨abc,sm⟩,nz,hg⟩ := small _ (inter_mem (op.mem_nhds (one rfl)) nb)
  have gt : 1 < ‖t^2‖ := by rw [norm_pow]; exact one_lt_pow₀ large (by decide)
  obtain ⟨n,lo,hi,inv⟩ := reach_annulus gt nz (le_of_lt sm)
  have hk : (t^2)^n*b ∈ K := ⟨lo,by simpa using hi⟩
  have hy : ((t^2)^n)⁻¹ ∈ O := by simpa [O] using inv
  apply avoid (show (((t^2)^n*b,((t^2)^n)⁻¹),(a,b,c)) ∈ _ from ⟨inside ⟨hk,hy⟩,abc⟩)
  exact scale_pow S h hd hg n

variable {p : ℕ} [Fact p.Prime] (R : Subgroup (SpecialLinearGroup I ℚ_[p]))

theorem integral_root (cl : IsClosed (R : Set (SpecialLinearGroup I ℚ_[p])))
    {b : ℚ_[p]} (hb : SpecialLinearGroup.transvection h b ∈ R) (z : ℤ_[p]) :
    SpecialLinearGroup.transvection h (z.val*b) ∈ R := by
  induction z using DenseRange.induction_on PadicInt.denseRange_natCast with
  | hp =>
    apply cl.preimage (f := fun x : ℤ_[p] => SpecialLinearGroup.transvection h (x.val*b))
    apply Continuous.subtype_mk
    change Continuous (fun x : ℤ_[p] => (SpecialLinearGroup.transvection h (x.val*b)).val)
    have ct : Continuous (fun x : ℤ_[p] => x.val) := continuous_subtype_val
    simp only [← pair_unip h]
    exact pair_cont i j continuous_const (ct.mul continuous_const) continuous_const
  | ih n =>
    rw [PadicInt.coe_natCast]
    induction n with
    | zero =>
      have e : SpecialLinearGroup.transvection h (0 : ℚ_[p]) = 1 := by
        apply Subtype.ext
        simp
      rw [Nat.cast_zero,zero_mul,e]
      exact one_mem _
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,SpecialLinearGroup.transvection_add]
      exact mul_mem ih hb

theorem all_root (cl : IsClosed (R : Set (SpecialLinearGroup I ℚ_[p])))
    {s : ℚ_[p]} {ns : s ≠ 0} (hd : diag2n h s ns ∈ R) (large : 1 < ‖s‖)
    (small : blocksNear R i j) (x : ℚ_[p]) : SpecialLinearGroup.transvection h x ∈ R := by
  obtain ⟨b,nz,hb⟩ := one_root R h cl hd large small
  have gt : 1 < ‖s^2‖ := by rw [norm_pow]; exact one_lt_pow₀ large (by decide)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x/b‖ gt
  rw [← norm_pow] at hn
  let q := (s^2)^n
  have nq : q ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ns)
  have hz : ‖x/b/q‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr nq)]
    exact hn.le
  let z : ℤ_[p] := ⟨x/b/q,hz⟩
  have hm : pairBlock i j 1 (z.val*b) 0 ∈
      (fun g : SpecialLinearGroup I ℚ_[p] => g.val) '' (R : Set (SpecialLinearGroup I ℚ_[p])) :=
    ⟨_,integral_root h R cl hb z,(pair_unip h _).symm⟩
  have exp := scale_pow R h hd hm n
  have eq : (s^2)^n * (z.val*b) = x := by
    change q * (x/b/q*b) = x
    field_simp
  rw [eq,mul_zero,pair_unip h] at exp
  obtain ⟨g,hg,e⟩ := exp
  rw [← show g = SpecialLinearGroup.transvection h x from Subtype.ext e]
  exact hg

end
end ACSP.SplitSL
