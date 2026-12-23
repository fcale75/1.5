import ACSP.HurwitzSpanBasis

/-!
# Interpreting the binary columns over the coefficient field

Match each block with multiples of a single basis vector.
The column identities imply that the generators preserve the
span over the smaller field.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

open Machine BaseField
variable {L : Type} [Field L] [Algebra L k] [Module L V] [IsScalarTower L k V]
    {n : ℕ} (c : Basis (Fin n) k V)

open BinaryMinor

variable [Algebra F L] {r : ℕ} (u : Basis (Fin r) F L) (b : ℕ → V)

def Matches : Prop :=
  ∀ (i : Fin r) (j : Fin n), b (i.val + r*j.val) = algebraMap L k (u i) • c j

def ColumnIdentity (m : ℕ) (w : Gen → ℕ → ℕ) : Prop :=
  ∀ (g : Gen) i, i < m → V.ρ (PresentedGroup.of g) (b i) =
    ∑ j ∈ Finset.range m, if (w g i).testBit j then b j else 0

theorem block_mem (matchb : Matches V c u b) (i : ℕ) (hi : i < n*r) :
    b i ∈ formSpace V c L := by
  obtain ⟨⟨l,j⟩,e⟩ := (pack (r := r) (d := n)).surjective ⟨i,hi⟩
  have eq : l.val + r*j.val = i := congrArg Fin.val e
  rw [← eq,matchb,IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

theorem column_mem (matchb : Matches V c u b) (hr : 0 < r)
    (one : u ⟨0,hr⟩ = 1) {w : Gen → ℕ → ℕ} (h : ColumnIdentity V b (n*r) w)
    (g : Gen) (j : Fin n) : V.ρ (PresentedGroup.of g) (c j) ∈ formSpace V c L := by
  have e := matchb ⟨0,hr⟩ j
  rw [one,map_one,one_smul] at e
  have lt : (⟨0,hr⟩ : Fin r).val + r*j.val < n*r := (pack (⟨0,hr⟩,j)).isLt
  rw [← e,h g _ lt]
  apply Submodule.sum_mem
  intro i hi
  split
  · exact block_mem V c u b matchb i (Finset.mem_range.mp hi)
  exact Submodule.zero_mem _

variable (gens : ∀ g : Gen, ∀ i, V.ρ (PresentedGroup.of g) (c i) ∈ formSpace V c L)
variable [Module F (descended V c gens)] [IsScalarTower F L (descended V c gens)]

theorem expanded_digits (matchb : Matches V c u b) (i : Fin (n*r)) :
    intoSpace V c gens (expanded u (formBasis V c gens) i) = b i.val := by
  obtain ⟨⟨l,j⟩,rfl⟩ := (pack (r := r) (d := n)).surjective i
  rw [expanded_into]
  exact (matchb l j).symm

theorem expanded_decode (matchb : Matches V c u b) (x : ℕ) :
    intoSpace V c gens (readBits (expanded u (formBasis V c gens)) x) =
      ∑ i ∈ Finset.range (n*r), if x.testBit i then b i else 0 := by
  let β := expanded u (formBasis V c gens)
  have e : readBits β x = ∑ i, if x.testBit i.val then β i else 0 := by
    rw [← β.sum_repr (readBits β x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [read_index,bits]
    split <;> simp
  rw [e,map_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact expanded_digits V c u b gens matchb i
  exact map_zero _


end
end ACSP.Hurwitz.FiniteModel
