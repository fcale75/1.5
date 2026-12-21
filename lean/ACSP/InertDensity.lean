import ACSP.UpperDensity

/-!
# Finding a quadratic extension with many inert places

Suppose sets of places inert in a finite family of quadratic extensions
can cover all but an arbitrarily small proportion of places. Some member
then meets a given set of positive upper density in positive upper density.
An upper bound for simultaneous splitting is sufficient. The original
set need not have a density.
-/
namespace ACSP.Counting
open Filter
noncomputable section
variable {J I : Type*} {C : Counting J} {S : Set J}

theorem Positive.meets (h : C.Positive S) (U : I → Set J)
    (cover : ∀ δ : ℝ, 0 < δ → ∃ L : Finset I, ∀ᶠ n in atTop,
      C.count n {j | ∀ i ∈ L, j ∉ U i} ≤ δ * C.total n) :
    ∃ i, C.Positive (S ∩ U i) := by
  by_contra! hn
  obtain ⟨ε,pos,many⟩ := h
  obtain ⟨L,hL⟩ := cover _ (half_pos pos)
  let A := {j | ∀ i ∈ L, j ∉ U i}
  have small : ∀ᶠ j in C.full, j ∈ S → j ∈ A := by
    have h' : ∀ᶠ j in C.full, ∀ i ∈ L, ¬(j ∈ S ∧ j ∈ U i) := by
      rw [eventually_all_finset]
      exact fun i _ => not_frequently.mp (fun hi => hn i (C.frequently.mp hi))
    exact h'.mono fun j hj hs i hi hu => hj i hi ⟨hs,hu⟩
  let B := {j | j ∈ S → j ∈ A}
  have hB : B ∈ C.full := small
  obtain ⟨n,large,a,b⟩ := (many.and_eventually (hL.and (hB _ (half_pos pos)))).exists
  have incl : S ⊆ A ∪ Bᶜ := by
    intro j hj
    exact or_iff_not_imp_right.mpr fun g => (not_not.mp g : j ∈ B) hj
  have le := (C.mono n incl).trans (C.union_le n A Bᶜ)
  change C.count n A ≤ _ at a
  linarith

/-- The Chebotarev input can allow a finite exceptional set depending
on the family. Only the limiting upper bound is needed. -/
theorem Positive.inert (h : C.Positive S) (U : I → Set J)
    (split : ∀ d : ℕ, ∃ L : Finset I, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      C.count n {j | ∀ i ∈ L, j ∉ U i} ≤ ((1/2 : ℝ)^d + η) * C.total n) :
    ∃ i, C.Positive (S ∩ U i) := by
  refine h.meets U ?_
  intro δ pos
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨d,hd⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  obtain ⟨L,hl⟩ := split d
  refine ⟨L,?_⟩
  simpa only [add_sub_cancel] using hl _ (sub_pos.mpr hd)

end
end ACSP.Counting
