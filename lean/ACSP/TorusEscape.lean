import ACSP.TorusOnCosets
import ACSP.SimilitudeOrders

/-! # Diagonal elements with an expanding entry

If a fixes UgJ, the matrix u⁻¹ diag(a) belongs to gJg⁻¹ for some u in U.
Its diagonal entries are those of a, so compactness bounds each one
uniformly on the stabilizer. -/
namespace ACSP.Picard.Sim
open CosetInduction Matrix
noncomputable section
variable {I : Type} {t : ℕ} [Fact t.Prime]
    (J : Subgroup (GroupAt ℚ_[t] I)) [CompactSpace J]
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I
local notation "U" => upper ℚ_[t] I
local notation "D" => Quotient (MulAction.orbitRel (U) ((G) ⧸ J))

theorem stabilizer_bounded (i : I) (j : Fin 3) (x : D) :
    letI := torusOnCosets (U) J diag normalizes
    ∃ M : ℝ, ∀ a : T, a • x = x → ‖(a.2 i j).val‖ ≤ M := by
  let _ := torusOnCosets (U) J diag normalizes
  obtain ⟨y,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  let f (h : J) := ((g*h.val*g⁻¹).2 i).val j j
  have cm : Continuous (fun h : J => (g*h.val*g⁻¹).2 i) :=
    (continuous_apply i).comp (continuous_snd.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  have cv : Continuous (fun h : J => ((g*h.val*g⁻¹).2 i).val) :=
    Units.continuous_val.comp cm
  have cf : Continuous f :=
    (continuous_apply j).comp ((continuous_apply j).comp cv)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨M,?_⟩
  intro a ha
  change doubleLabel (U) J (QuotientGroup.mk (diag a * g)) =
    doubleLabel (U) J (QuotientGroup.mk g) at ha
  obtain ⟨u,hu⟩ := MulAction.orbitRel_apply.mp (Quotient.exact ha)
  change (QuotientGroup.mk (u.val * g) : (G) ⧸ J) = QuotientGroup.mk (diag a*g) at hu
  have hh := QuotientGroup.eq.mp hu
  have b := hM ⟨_,hh⟩ (Set.mem_univ _)
  change ‖((g * ((u.val*g)⁻¹ * (diag a*g)) * g⁻¹).2 i).val j j‖ ≤ M at b
  rw [show g * ((u.val*g)⁻¹ * (diag a*g)) * g⁻¹ = u.val⁻¹ * diag a by group] at b
  have one := ((mem_upper.mp ((U).inv_mem u.property)).2 i).2 j
  change ‖(((u.val⁻¹).2 i)*diagGL (a.2 i)).val j j‖ ≤ M at b
  rwa [Units.val_mul,diagGL_val,Matrix.mul_diagonal,one,one_mul] at b

theorem infinite_orbit (a : T) (large : ∃ i j, 1 < ‖(a.2 i j).val‖) :
    letI := torusOnCosets (U) J diag normalizes
    ∀ x : D, Function.Injective (fun n : ℕ => a ^ n • x) := by
  let _ := torusOnCosets (U) J diag normalizes
  intro x
  obtain ⟨i,j,gt⟩ := large
  obtain ⟨M,hM⟩ := stabilizer_bounded J i j x
  have entry (b : T) (n : ℕ) : ‖((b^n).2 i j).val‖ = ‖(b.2 i j).val‖^n := by
    change ‖((b.2 i j)^n).val‖ = _
    rw [Units.val_pow_eq_pow_val,norm_pow]
  have nofix (b : T) (hb : 1 < ‖(b.2 i j).val‖) (fix : b • x = x) : False := by
    have powers (n : ℕ) : b^n • x = x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ',mul_smul,ih,fix]
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hb
    apply hn.not_ge
    simpa only [entry] using
      hM (b^n) (powers n)
  have diff (m n : ℕ) (lt : m < n) (eq : a^m • x = a^n • x) : False := by
    apply nofix (a^(n-m))
    · simp only [entry]
      exact one_lt_pow₀ gt (Nat.sub_pos_of_lt lt).ne'
    apply (MulAction.toPerm (a^m)).injective
    change a^m • (a^(n-m) • x) = a^m • x
    rw [← mul_smul,← pow_add,Nat.add_sub_of_le lt.le,eq]
  intro m n eq
  exact le_antisymm (le_of_not_gt (fun h => diff n m h eq.symm))
    (le_of_not_gt (fun h => diff m n h eq))

end
end ACSP.Picard.Sim
