import ACSP.RootSign

/-!
# Counting independent quadratic characters

Sum the product of 1 + χᵢ over the joint image. Only the
identity contributes. On expanding the product only the
constant term has nonzero sum.
-/
namespace ACSP.TwoLines
open Filter
noncomputable section

def weight : Multiplicative (ZMod 2) →* ℤ where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 1
    · simp [ha]
    by_cases hb : b = 1
    · simp [hb]
    simp [quadratic_mul ha hb,ha,hb]

theorem weight_neg {u : Multiplicative (ZMod 2)} (h : u ≠ 1) : weight u = -1 :=
  ite_eq_right h

variable {I H : Type} [Group H] [Fintype H]

theorem sum_zero (χ : I → Quadratic H) (S : Finset I)
    (ne : ∃ h : H, ∏ i ∈ S, χ i h ≠ 1) :
    (∑ h : H, ∏ i ∈ S, weight (χ i h)) = 0 := by
  obtain ⟨u,hu⟩ := ne
  have m := weight_neg hu
  rw [map_prod] at m
  have eq := Equiv.sum_comp (Equiv.mulLeft u) (fun h => ∏ i ∈ S, weight (χ i h))
  change (∑ h : H, ∏ i ∈ S, weight (χ i (u * h))) = ∑ h : H, ∏ i ∈ S, weight (χ i h) at eq
  simp only [map_mul,Finset.prod_mul_distrib,m,neg_one_mul,Finset.sum_neg_distrib] at eq
  omega

theorem image_size (χ : I → Quadratic H) (L : Finset I)
    (sep : ∀ h : H, h ≠ 1 → ∃ i ∈ L, χ i h ≠ 1)
    (ind : ∀ S ⊆ L, S.Nonempty → ∃ h : H, ∏ i ∈ S, χ i h ≠ 1) :
    Nat.card H = 2^L.card := by
  let f := fun h : H => ∏ i ∈ L, (1 + weight (χ i h))
  have a : ∑ h, f h = (2:ℤ)^L.card := by
    rw [Fintype.sum_eq_single 1]
    · simp [f]
    intro h hn
    obtain ⟨i,hi,ne⟩ := sep h hn
    exact Finset.prod_eq_zero hi (by rw [weight_neg ne]; norm_num)
  have b : ∑ h, f h = (Nat.card H:ℤ) := by
    unfold f
    simp only [Finset.prod_one_add]
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
    · simp [Nat.card_eq_fintype_card]
    intro S hs ne
    exact sum_zero χ S (ind S (Finset.mem_powerset.mp hs) (Finset.nonempty_iff_ne_empty.mpr ne))
  exact_mod_cast b.symm.trans a

variable {G : Type} [Group G] [TopologicalSpace G]

theorem joint_quotient (χ : I → Quadratic G) (lc : ∀ i, IsLocallyConstant (χ i)) (L : Finset I)
    (ind : ∀ S ⊆ L, S.Nonempty → ∃ g : G, ∏ i ∈ S, χ i g ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H), Function.Surjective p ∧
      IsLocallyConstant p ∧ Nat.card H = 2^L.card ∧
      ∀ g, p g = 1 ↔ ∀ i ∈ L, χ i g = 1 := by
  classical
  let p : G →* (L → Multiplicative (ZMod 2)) := MonoidHom.pi fun i => χ i.val
  let _ := Fintype.ofFinite p.range
  have ker (g : G) : p.rangeRestrict g = 1 ↔ ∀ i ∈ L, χ i g = 1 := by
    constructor
    · intro e i hi
      exact congrFun (congrArg Subtype.val e) ⟨i,hi⟩
    intro h
    exact Subtype.ext (funext fun i => h _ i.property)
  refine ⟨p.range,inferInstance,inferInstance,p.rangeRestrict,p.rangeRestrict_surjective,?_,?_,ker⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have near : ∀ᶠ g' in nhds g, ∀ i ∈ L, χ i g' = χ i g :=
      (eventually_all_finset L).mpr fun i _ => (IsLocallyConstant.iff_eventually_eq _).mp (lc i) g
    exact near.mono fun g' h => Subtype.ext (funext fun i => h _ i.property)
  let ξ : I → Quadratic p.range := fun i => if h : i ∈ L then
    { toFun := fun x => x.val ⟨i,h⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl } else 1
  have same (g : G) (i : I) (hi : i ∈ L) : ξ i (p.rangeRestrict g) = χ i g := by
    unfold ξ
    rw [dite_eq_left hi]
    rfl
  apply image_size ξ
  · intro x nx
    obtain ⟨g,rfl⟩ := p.rangeRestrict_surjective x
    have h := mt (ker g).mpr nx
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    exact ⟨i,hi,by rw [same _ _ hi]; exact e⟩
  intro S hs ne
  obtain ⟨g,hg⟩ := ind S hs ne
  refine ⟨p.rangeRestrict g,?_⟩
  exact fun e => hg ((Finset.prod_congr rfl fun i hi => (same g i (hs hi)).symm).trans e)

end
end ACSP.TwoLines
