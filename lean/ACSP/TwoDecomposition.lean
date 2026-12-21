import ACSP.TwoPrincipal

/-!
# Contraction of the upper unitriangular subgroup

Use the diagonal with entries 1, x⁻¹ as x tends to zero.
The entry in position (i,j) above the diagonal acquires the
factor x^(j-i). One diagonal works for a finite set of elements
simultaneously.
-/
namespace ACSP.Picard.GLTwo
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] {O : Subring F} {b : O}

def contracting (x : Fˣ) : GL (Fin 2) F := diagGL (fun i => (x^i.val)⁻¹)

theorem contract_entry (x : Fˣ) (g : GL (Fin 2) F) {i j : Fin 2} (lt : i < j) :
    (contracting x * g * (contracting x)⁻¹).val i j = x.val^(j.val-i.val) * g.val i j := by
  rw [contracting,diag_conj,inv_inv,Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val]
  have e : (x^i.val)⁻¹ * x^j.val = x^(j.val-i.val) := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le (show i.val ≤ j.val from lt.le)]
  rw [mul_right_comm,← Units.val_mul,e]

variable [TopologicalSpace F] [IsTopologicalRing F]
    (π : Fˣ) (lim : Tendsto (fun n : ℕ => π.val^n) atTop (𝓝 0))

include lim in
theorem contract_limit (g : GL (Fin 2) F) (h : g ∈ upperOnes (Fin 2) F) (i j : Fin 2) :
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
theorem contract (good : InvertibleLevel b) (nz : b.val ≠ 0)
    (op : (O : Set F) ∈ 𝓝 0) (S : Set (upperOnes (Fin 2) F)) (fin : S.Finite) :
    ∃ g : GL (Fin 2) F, ∀ u ∈ S, g * u.val * g⁻¹ ∈ principal b good := by
  let g : ℕ → GL (Fin 2) F := fun n => contracting (π^n)
  have near : ∀ᶠ n in atTop, ∀ u ∈ S, g n * u.val * (g n)⁻¹ ∈ principal b good := by
    apply (eventually_all_finite fin).mpr
    intro u _
    have e : ∀ᶠ n in atTop, ∀ i j : Fin 2,
        b.val⁻¹ * ((g n * u.val * (g n)⁻¹).val - 1) i j ∈ O := by
      simp only [eventually_all]
      intro i j
      have h := (contract_limit π lim _ u.property i j).const_mul b.val⁻¹
      rw [mul_zero] at h
      exact h.eventually op
    filter_upwards [e] with n hn
    exact principal_entry nz _ hn
  obtain ⟨n,h⟩ := near.exists
  exact ⟨g n,h⟩

omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem decomposition (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O) :
    Iwasawa (upperOnes (Fin 2) F) diagGL (Set.range (integral O)) := by
  intro g
  obtain ⟨C,h,_,_⟩ := clear_entry val g 1 0 1 (by decide)
  have tri : (g * integral O C).val.IsUpperTriangular := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact h | contradiction
  obtain ⟨u,hu,d,eq⟩ := upper_split _ tri
  exact ⟨u,hu,d,integral O C⁻¹,⟨_,rfl⟩,by rw [← eq,map_inv,mul_inv_cancel_right]⟩

theorem diag_cont : Continuous (diagGL (J := Fin 2) (F := F)) := by
  apply Units.continuous_iff.mpr
  exact ⟨(continuous_pi fun a => Units.continuous_val.comp (continuous_apply a)).matrix_diagonal,
    (continuous_pi fun a => Units.continuous_val.comp (continuous_apply a).inv).matrix_diagonal⟩

omit [IsTopologicalRing F] in
theorem generators {S : Set Fˣ} (cp : IsCompact S) (one : 1 ∈ S)
    (gen : Submonoid.closure S = ⊤) :
    ∃ R : Set (Fin 2 → Fˣ), IsCompact R ∧ Submonoid.closure R = ⊤ := by
  exact ⟨Set.univ.pi (fun _ => S),isCompact_univ_pi fun _ => cp,
    by rw [Submonoid.closure_pi (fun _ => one),gen,Submonoid.pi_top]⟩

end
end ACSP.Picard.GLTwo
