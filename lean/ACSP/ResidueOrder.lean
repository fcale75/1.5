import ACSP.ValuationReduction

/-!
# A contracting integer invertible in the coefficients

The residue field order q is zero in the residue field. If it
had norm one, two close powers would imply that a positive power
was congruent to one. Compactness rules this out. The existence of
a nontrivial residue character makes q invertible in the coefficients.
-/
namespace ACSP.Sp.Gauss
open Parameter IsLocalRing Filter Topology
noncomputable section
variable {P : Type} [NontriviallyNormedField P] {O : Subring P}
    (A : Integral O) [IsLocalRing O]

include A in
theorem contracts [CompactSpace O] {x : O} (z : residue O x = 0) : ‖x.val‖ < 1 := by
  by_contra! h
  have norm := le_antisymm (A.bounded _ x.property) h
  have cp : IsCompact (O : Set P) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨a,_,φ,inc,lim⟩ := cp.tendsto_subseq (x := fun n : ℕ => x.val ^ n)
    (fun n => O.pow_mem x.property n)
  have d := (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).norm
  obtain ⟨n,hn⟩ := (d.eventually (gt_mem_nhds (by simp : ‖a-a‖ < 1))).exists
  change ‖x.val ^ φ n - x.val ^ φ (n+1)‖ < 1 at hn
  have lt := inc (Nat.lt_succ_self n)
  let m := φ (n+1) - φ n
  have ne : m ≠ 0 := (Nat.sub_pos_of_lt lt).ne'
  have eq : x.val ^ φ n - x.val ^ φ (n+1) = x.val ^ φ n * (1 - x.val ^ m) := by
    unfold m
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le lt.le]
  rw [eq,norm_mul,norm_pow,norm,one_pow,one_mul] at hn
  have e := small A (x := 1 - x^m) hn
  rw [map_sub,map_one,map_pow,z,zero_pow ne,sub_zero] at e
  exact one_ne_zero e

omit [IsLocalRing O] in
theorem local_ring (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O) : IsLocalRing O :=
  (ValuationSubring.ofSubring O val).isLocalRing

omit [IsLocalRing O] in
theorem order {k : Type} [Field k] {ψ : P → kˣ} [CompactSpace O]
    (B : Base O ψ) (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O) :
    ∃ q : ℕ, (q:k) ≠ 0 ∧ Tendsto (fun n : ℕ => (q:P)^n) atTop (𝓝 0) := by
  let _ := local_ring val
  have := finite_residue B.integral
  let _ := Fintype.ofFinite (ResidueField O)
  obtain ⟨π,R⟩ := principal B.integral val
  obtain ⟨χ,C⟩ := R.character B
  let q := Fintype.card (ResidueField O)
  refine ⟨q,C.card,tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩
  have z : residue O (q:O) = 0 := by rw [map_natCast]; exact Nat.cast_card_eq_zero _
  simpa using contracts B.integral z

end
end ACSP.Sp.Gauss
