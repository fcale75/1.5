import HighTwist

/-! # Vanishing in positive cohomological degree for positive twists of free diagrams -/
namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {ι : Type} [DecidableEq ι]

variable {L : Type} (D : L → Set ι)

theorem bound_component [CharP k 2] (n : ℕ) (x : Finset ι → L →₀ k)
    (hx : x ∈ cycles (monomials D k) n) (l : L) (pos : 0 < n) (i : ι) (hi : i ∉ D l) :
    act (component l) x ∈ boundaries (monomials D k) n := by
  let z := act (component l) x
  have hz : diff (k := k) z = 0 := by
    unfold z
    rw [commute,show diff (k := k) x = 0 from hx.2,map_zero]
  have aux (J : Finset ι) (h : insertAt i z J ≠ 0) :
      i ∉ J ∧ x (insert i J) l ≠ 0 ∧ D l ⊆ J := by
    have m : i ∉ J := fun m => h (ite_eq_left m)
    rw [insertAt,ite_eq_right m] at h
    change Finsupp.single l (x (insert i J) l) ≠ 0 at h
    have ne : x (insert i J) l ≠ 0 := fun e => h (by rw [e,Finsupp.single_zero])
    refine ⟨m,ne,fun j hj => ?_⟩
    have t := hx.1.1 (insert i J) l ne hj
    exact (Finset.mem_insert.mp t).resolve_left fun e => hi (e ▸ hj)
  refine ⟨insertAt i z,⟨fun J => ?_,fun J h => ?_⟩,contraction i z hz⟩
  · by_cases e : insertAt i z J = 0
    · rw [e]
      exact Submodule.zero_mem _
    obtain ⟨m,_,b⟩ := aux J e
    rw [insertAt,ite_eq_right m]
    exact single_mem D J l _ b
  · obtain ⟨m,ne,_⟩ := aux J h
    have t := (hx.1.2 (insert i J) (fun e => ne (by rw [e];rfl))).2
    rw [Finset.card_insert_of_notMem m] at t
    exact ⟨Finset.card_pos.mp (by omega),by omega⟩

variable [Fintype ι] {G : Type} {r : ℕ}
namespace Twist

def poles (o : ι) (m : ℕ) (l : G × Weight ι r) : Set ι :=
  {j | l.2.val j + (if j = o then (m:ℤ) else 0) < 0}

theorem free_chart (o : ι) (m : ℕ) (J : Finset ι) (hJ : J.Nonempty) :
    (action k G r o).twist (monomials negative k) o m J = monomials (poles o m) k J := by
  obtain ⟨i,hi⟩ := hJ
  apply le_antisymm
  · rw [Action.twist_chart (stable o) o m hi]
    rintro _ ⟨x,hx,rfl⟩
    apply test hx
    intro l _ hl
    rw [on_single]
    apply single_mem
    intro z hz
    by_contra h
    have ne : z ≠ i := fun e => h (e.symm ▸ hi)
    have w : 0 ≤ l.2.val z := le_of_not_gt fun a => h (hl a)
    have s : ∑ z, (m • step o i) z = 0 := by
      simp only [Pi.smul_apply,← Finset.smul_sum,step_sum,smul_zero]
    change (normalize o (m • step o i) + l.2.val) z + (if z = o then (m:ℤ) else 0) < 0 at hz
    rw [normalized o s] at hz
    by_cases b : z = o
    · subst z
      simp [step,basis,ne] at hz
      omega
    · simp [step,basis,ne,b] at hz
      omega
  · intro x hx
    rw [Action.mem_twist (stable o) o m hi]
    apply test hx
    intro l _ hl
    rw [on_single]
    apply single_mem
    exact shift_subset hi o o m l fun z h => le_of_not_gt fun a => h (hl a)

theorem no_full_poles (o : ι) {m : ℕ} (hm : r ≤ m) (l : G × Weight ι r) :
    ∃ i, i ∉ poles o m l := by
  by_contra! h
  have : Nonempty ι := ⟨o⟩
  have t : ∑ j, (l.2.val j + (if j = o then (m:ℤ) else 0)) < ∑ _ : ι, (0:ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  simp only [Finset.sum_add_distrib,l.2.property,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const_zero] at t
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem same_cochains {M N : Finset ι → Submodule k V}
    (h : ∀ J : Finset ι, J.Nonempty → M J = N J) (n : ℕ) : cochains M n = cochains N n := by
  ext x
  constructor <;> rintro ⟨hx,hs⟩ <;> refine ⟨fun J => ?_,hs⟩
  · by_cases e : x J = 0
    · rw [e]; exact Submodule.zero_mem _
    rw [← h J (hs J e).1]; exact hx J
  · by_cases e : x J = 0
    · rw [e]; exact Submodule.zero_mem _
    rw [h J (hs J e).1]; exact hx J

theorem free_high [CharP k 2] (o : ι) {m n : ℕ} (hm : r ≤ m) (pos : 0 < n) :
    cycles ((action k G r o).twist (monomials negative k) o m) n ≤
    boundaries ((action k G r o).twist (monomials negative k) o m) n := by
  unfold cycles boundaries
  have eq := same_cochains (free_chart (G := G) (r := r) (k := k) o m)
  rw [eq (n+1),eq n]
  intro x hx
  obtain ⟨s,eq⟩ := decompose x
  rw [← eq]
  apply Submodule.sum_mem
  intro l _
  obtain ⟨i,hi⟩ := no_full_poles o hm l
  exact bound_component _ n x hx l pos i hi

end Twist
end
end ACSP.Polarization.Finiteness.Diagram
