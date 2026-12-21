import ACSP.HamiltonDenominators

/-! # A common odd denominator for two systems of local lattices -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I : Type} [Field F] [NumberField F] [Fintype I]
    (v : OddPlace F)


def standardGroup : AddSubgroup (Vec I (FieldAt v)) where
  carrier := Parameter.lattice (ringAt v)
  zero_mem' := fun _ => (ringAt v).zero_mem
  add_mem' hx hy := fun i => (ringAt v).add_mem (hx i) (hy i)
  neg_mem' hx := fun i => (ringAt v).neg_mem (hx i)

omit [Fintype I] in
theorem standard_compact : IsCompact (standardGroup (I := I) v : Set (Vec I (FieldAt v))) :=
  isCompact_pi_infinite fun _ => isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v.val)

theorem standard_open : IsOpen (standardGroup (I := I) v : Set (Vec I (FieldAt v))) := by
  have op : IsOpen (ringAt v : Set (FieldAt v)) := Valued.isOpen_integer _
  change IsOpen {x : Vec I (FieldAt v) | ∀ i, x i ∈ ringAt v}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => op.preimage (continuous_apply i)

omit [Fintype I] in
theorem eventually_inside (U : AddSubgroup (Vec I (FieldAt v)))
    (op : IsOpen (U : Set (Vec I (FieldAt v)))) (A : Set (Vec I (FieldAt v))) (cp : IsCompact A) :
    ∀ᶠ j : OddIndex in atTop, ∀ x ∈ A, j.n • x ∈ U := by
  let S (n : ℕ) := {x : Vec I (FieldAt v) | (v.p^n : ℕ) • x ∈ U}
  have openS (n) : IsOpen (S n) := op.preimage (continuous_const_smul _)
  have cover : A ⊆ ⋃ n, S n := by
    intro x _
    have lim : Tendsto (fun n : ℕ => (v.p^n : ℕ) • x) atTop (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,zero_mul,Pi.zero_apply] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one v.decay).mul_const (x i)
    obtain ⟨n,hn⟩ := (lim.eventually (op.mem_nhds U.zero_mem)).exists
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨s,sub⟩ := cp.elim_finite_subcover S openS cover
  have ev : ∀ᶠ j : OddIndex in atTop, ∀ n ∈ s, (⟨v.p^n,v.odd.pow⟩ : OddIndex) ≤ j :=
    (eventually_all_finite s.finite_toSet).mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [ev] with j hj
  intro x hx
  obtain ⟨n,hn,e⟩ := Set.mem_iUnion₂.mp (sub hx)
  obtain ⟨a,ha⟩ := hj n hn
  rw [ha,OddIndex.n_mul,mul_smul]
  exact U.nsmul_mem e _


end
end ACSP.Arithmetic.HamiltonSplit

