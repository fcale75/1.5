import ACSP.CurveSectionFiber

/-! # A nonzero section of O(n[0]) has between one and n distinct zeros

The bound counts both affine points over a root when necessary.
The point at infinity occurs exactly when the pole order is less than n.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {n : ℕ}

def affineZeros (z : Space k n) : Finset (Points k) :=
  (poly z).roots.toFinset.biUnion (fiber z)

theorem affine_card {z : Space k n} (nz : z ≠ 0) :
    (affineZeros z).card ≤ (poly z).natDegree := by
  apply Finset.card_biUnion_le.trans
  apply le_trans _ (card_roots' (poly z))
  rw [← Multiset.toFinset_sum_count_eq]
  apply Finset.sum_le_sum
  intro x hx
  rw [count_roots]
  exact fiber_card nz ((mem_roots (nonzero nz)).mp (Multiset.mem_toFinset.mp hx))

theorem affine_mem {z : Space k n} (nz : z ≠ 0) (P : Points k) :
    P ∈ affineZeros z ↔ P ≠ 0 ∧ vanishes z P := by
  rw [affineZeros,Finset.mem_biUnion]
  constructor
  · rintro ⟨x,_,h⟩
    obtain ⟨e,hz⟩ := (fiber_mem z x P).mp h
    refine ⟨?_,hz⟩
    have ne : above x ≠ 0 := Affine.Point.some_ne_zero _
    rcases e with rfl|rfl
    · exact ne
    exact neg_ne_zero.mpr ne
  rintro ⟨ne,hz⟩
  cases P with
  | zero => exact (ne rfl).elim
  | some x y h =>
    refine ⟨x,Multiset.mem_toFinset.mpr ((mem_roots (nonzero nz)).mpr
      ((root_iff z h).mpr (Or.inl hz))),(fiber_mem ..).mpr ⟨?_,hz⟩⟩
    exact Abscissa.from_num (all_x x).choose_spec (by exact (mul_one x).symm)

/-- The zero vector is assigned the empty set. Only nonzero sections
are used for counting. -/
def zeros (z : Space k n) : Finset (Points k) :=
  if z = 0 then ∅ else
    if (poly z).natDegree < n then insert 0 (affineZeros z) else affineZeros z

theorem zeros_mem (z : Space k n) (P : Points k) :
    P ∈ zeros z ↔ z ≠ 0 ∧ vanishes z P := by
  by_cases nz : z = 0
  · simp [zeros,nz]
  rw [zeros,ite_eq_right nz]
  by_cases e : P = 0
  · subst P
    have at_zero : vanishes z 0 ↔ (poly z).natDegree < n := Iff.rfl
    split
    · next h => exact iff_of_true (Finset.mem_insert_self _ _) ⟨nz,at_zero.mpr h⟩
    · next h => rw [affine_mem nz,at_zero]; simp [h]
  split <;> simp [affine_mem nz,e,nz]

theorem zeros_bound {z : Space k n} (nz : z ≠ 0) : (zeros z).card ≤ n := by
  have bound := affine_card nz
  rw [zeros,ite_eq_right nz]
  split
  · exact (Finset.card_insert_le _ _).trans (by omega)
  exact bound.trans (degree_le z)

theorem zeros_nonempty (pos : 0 < n) {z : Space k n} (nz : z ≠ 0) :
    (zeros z).Nonempty := by
  by_cases h : (poly z).natDegree < n
  · exact ⟨0,(zeros_mem _ _).mpr ⟨nz,h⟩⟩
  have d : 0 < (poly z).degree := natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (poly z) d.ne'
  obtain ⟨y,hy⟩ := all_x x
  rcases (root_iff z hy).mp hx with a|a <;> exact ⟨_,(zeros_mem _ _).mpr ⟨nz,a⟩⟩

theorem zeros_scale (z : Space k n) {c : k} (hc : c ≠ 0) : zeros (c • z) = zeros z := by
  ext P
  rw [zeros_mem,zeros_mem,scale z hc]
  simp [hc]

def zeroData (L : Translations k (Space k n) n) (pos : 0 < n)
    (moves : ∀ u, n • u = 0 → ∀ z : Space k n, z ≠ 0 →
      ∀ x, vanishes (L.op u z) x ↔ vanishes z (x+u)) : L.Zeros where
  set := zeros
  some_zero _ := zeros_nonempty pos
  bound _ := zeros_bound
  scale z _ := zeros_scale z
  translate := by
    intro u hu z x
    rw [zeros_mem,zeros_mem,(L.op u).map_ne_zero_iff]
    exact and_congr_right fun nz => moves u hu z nz x

end
end ACSP.Inversion.HamiltonCurve.Pole
