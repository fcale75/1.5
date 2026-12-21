import ACSP.SimilitudeLevels

/-! # Principal level on a module and its twisted dual -/
namespace ACSP.Picard.Sim
open Matrix Shear Depth
open scoped Matrix
noncomputable section

variable {t : ℕ} [Fact t.Prime] {I : Type}
local notation "O" => PadicInt.subring t
local notation "k" => ℚ_[t]

def fixesColumns (b : O) (A : Mat k) : Prop :=
  ∀ v : Fin 3 → k, (∀ j, v j ∈ O) → ∀ j, ∃ u : O,
    (A *ᵥ v) j - v j = b.val * u.val

theorem fixesColumns_iff (b : O) (A : Mat k) :
    fixesColumns b A ↔ ∃ X : Mat O, A = entry b X := by
  constructor
  · intro h
    have col (j : Fin 3) (i : Fin 3) :
        ∃ u : O, A i j - (1 : Mat k) i j = b.val * u.val := by
      have h1 : ∀ l, (Pi.single j (1:k) : Fin 3 → k) l ∈ O := by
        intro l
        by_cases e : l = j <;> simp [e]
      simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply] using h _ h1 i
    choose X hx using col
    refine ⟨Matrix.of fun i j => X j i,?_⟩
    rw [entry_val]
    ext i j
    exact (sub_eq_iff_eq_add'.mp (hx j i))
  rintro ⟨X,rfl⟩ v hv j
  let w : Fin 3 → O := fun i => ⟨v i,hv i⟩
  refine ⟨(X *ᵥ w) j,?_⟩
  rw [entry_val,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul]
  congr 1

theorem transposed_entry (b : O) (X : Mat O) : (entry b X)ᵀ = entry b Xᵀ := by
  rw [entry_val,entry_val,transpose_add,transpose_one,transpose_smul]
  rfl

theorem full_iff_columns [Nonempty I] (q : ℕ) (g : GroupAt k I) :
    g ∈ fullLevel t I q ↔
    ∀ i, fixesColumns ((t:O)^(2*q+2)) (g.2 i).val ∧
      fixesColumns ((t:O)^(2*q+2)) (g.1.val • ((g.2 i)⁻¹).valᵀ) := by
  let b := (t:O)^(2*q+2)
  simp only [fixesColumns_iff]
  constructor
  · intro h i
    refine ⟨(mem_full.mp h).2 i,?_⟩
    obtain ⟨X,hx⟩ := (scalar_entry b g).mpr (mem_full.mp h).1
    rw [scalar_block] at hx
    obtain ⟨Y,hy⟩ := (mem_full.mp ((fullLevel t I q).inv_mem h)).2 i
    change ((g.2 i)⁻¹).val = entry b Y at hy
    rw [← one_mul ((g.2 i)⁻¹).valᵀ,← Matrix.smul_mul,hx,hy,transposed_entry,entry_mul]
    exact ⟨_,rfl⟩
  intro h
  refine mem_full.mpr ⟨(scalar_entry b g).mp ?_,fun i => (h i).1⟩
  let i := Classical.arbitrary I
  obtain ⟨X,hx⟩ := (h i).1
  obtain ⟨Y,hy⟩ := (h i).2
  have e : blockMap none (addScalar t I g) =
      (g.2 i).valᵀ * (g.1.val • ((g.2 i)⁻¹).valᵀ) := by
    rw [scalar_block,Matrix.mul_smul,← transpose_mul,Units.inv_mul,transpose_one]
  rw [e,hy,hx,transposed_entry,entry_mul]
  exact ⟨_,rfl⟩

end
end ACSP.Picard.Sim
