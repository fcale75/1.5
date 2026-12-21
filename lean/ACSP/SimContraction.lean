import ACSP.SimCompact

/-!
# Contraction of the upper unitriangular subgroup

Use the diagonal with entries 1, x⁻¹, x⁻² as x tends to zero.
The entry in position (i,j) above the diagonal acquires the
factor x^(j-i). One diagonal works for a finite set of elements
at all the places simultaneously.
-/
namespace ACSP.Picard.Sim
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {F I : Type} [Field F] {O : Subring F} {b : O}

def contracting (x : Fˣ) : GL (Fin 3) F := diagGL (fun i => (x^i.val)⁻¹)

theorem contract_entry (x : Fˣ) (g : GL (Fin 3) F) {i j : Fin 3} (lt : i < j) :
    (contracting x * g * (contracting x)⁻¹).val i j = x.val^(j.val-i.val) * g.val i j := by
  rw [contracting,diag_conj,inv_inv,Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val]
  have e : (x^i.val)⁻¹ * x^j.val = x^(j.val-i.val) := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le (show i.val ≤ j.val from lt.le)]
  rw [mul_right_comm,← Units.val_mul,e]

variable [TopologicalSpace F] [IsTopologicalRing F]
    (π : Fˣ) (lim : Tendsto (fun n : ℕ => π.val^n) atTop (𝓝 0))

include lim in
theorem contract_limit (g : GL (Fin 3) F) (h : g ∈ upperOnes (Fin 3) F) (i j : Fin 3) :
    Tendsto (fun n : ℕ =>
      ((contracting (π^n) * g * (contracting (π^n))⁻¹).val - 1) i j) atTop (𝓝 0) := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · simp only [Matrix.sub_apply,contract_entry _ _ lt,Matrix.one_apply_ne lt.ne,sub_zero,
      Units.val_pow_eq_pow_val]
    simpa only [zero_pow (Nat.sub_pos_of_lt lt).ne',zero_mul] using
      (lim.pow (j.val-i.val)).mul_const (g.val i j)
  · have z (n : ℕ) :
        ((contracting (π^n) * g * (contracting (π^n))⁻¹).val - 1) i i = 0 := by
      rw [contracting,Matrix.sub_apply,(upper_normal _ h).2 i,Matrix.one_apply_eq,sub_self]
    simp only [z]
    exact tendsto_const_nhds
  · have z (n : ℕ) :
        ((contracting (π^n) * g * (contracting (π^n))⁻¹).val - 1) i j = 0 := by
      rw [contracting,Matrix.sub_apply,(upper_normal _ h).1 gt,Matrix.one_apply_ne gt.ne',sub_self]
    simp only [z]
    exact tendsto_const_nhds

include lim in
theorem contract [Finite I] (good : InvertibleLevel b) (nz : b.val ≠ 0)
    (op : (O : Set F) ∈ 𝓝 0) (S : Set (upper F I)) (fin : S.Finite) :
    ∃ g : GroupAt F I, ∀ u ∈ S, g * u.val * g⁻¹ ∈ principal I b good := by
  let g : ℕ → GroupAt F I := fun n => (1,fun _ => contracting (π^n))
  have near : ∀ᶠ n in atTop, ∀ u ∈ S, g n * u.val * (g n)⁻¹ ∈ principal I b good := by
    apply (eventually_all_finite fin).mpr
    intro u _
    obtain ⟨one,un⟩ := mem_upper.mp u.property
    have e : ∀ᶠ n in atTop, ∀ (v : I) (i j : Fin 3),
        b.val⁻¹ * (((g n * u.val * (g n)⁻¹).2 v).val - 1) i j ∈ O := by
      simp only [eventually_all]
      intro v i j
      have h := (contract_limit π lim _ (un v) i j).const_mul b.val⁻¹
      rw [mul_zero] at h
      exact h.eventually op
    filter_upwards [e] with n hn
    exact ⟨by simp [one],fun v => principal_entry nz _ (hn v)⟩
  obtain ⟨n,h⟩ := near.exists
  exact ⟨g n,h⟩

end
end ACSP.Picard.Sim
