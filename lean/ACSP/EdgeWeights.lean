import ACSP.StabilizerWeight
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting edges between two orbits

Take all neighbors z of x in the orbit of y. A translate of the edge
(x,z) ending at y has the form (u,y). Its possible initial vertices u
constitute one orbit under the stabilizer of y. Distribute the weight
of x equally among those u. Reversing edges gives the same distribution.
-/
namespace ACSP.ClassSet
open MulAction
noncomputable section
variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

def joins (x y z u : X) : Prop := ∃ g : G, g • x = u ∧ g • z = y

open scoped Classical in
def share (b x y z u : X) : ℚ :=
  if joins G x y z u then weight G b x / count G z x else 0

theorem reverse_joins (x y z u : X) : joins G x y z u ↔ joins G y x u z := by
  constructor <;> rintro ⟨g, rfl, rfl⟩ <;>
    exact ⟨g⁻¹, inv_smul_smul _ _, inv_smul_smul _ _⟩

theorem joins_iff (x z u : X) (g : G) :
    joins G x (g • z) z u ↔ u ∈ orbit (stabilizer G (g • z)) (g • x) := by
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨k, e, f⟩
    exact ⟨⟨k * g⁻¹, mem_stabilizer_iff.mpr (by rw [mul_smul, inv_smul_smul, f])⟩,
      by change (k*g⁻¹) • g • x = u; rw [mul_smul, inv_smul_smul, e]⟩
  rintro ⟨k, e⟩
  exact ⟨k.val * g, (mul_smul _ _ _).trans e, (mul_smul _ _ _).trans k.property⟩

variable {G}
namespace FiniteSuborbits

theorem share_symm (h : FiniteSuborbits G X) (b : X)
    (inv : ∀ (g : G) (x : X), weight G b (g • x) = weight G b x) (x y z u : X) :
    share G b x y z u = share G b y x u z := by
  classical
  unfold share
  by_cases j : joins G x y z u
  · rw [ite_eq_left j, ite_eq_left ((reverse_joins G _ _ _ _).mp j)]
    obtain ⟨g,rfl,rfl⟩ := j
    rw [inv, count_smul, div_eq_div_iff (h.positive _ _).ne' (h.positive _ _).ne']
    exact h.balance b x z
  rw [ite_eq_right j, ite_eq_right (mt (reverse_joins G _ _ _ _).mpr j)]

open scoped Classical in
theorem share_sum (h : FiniteSuborbits G X) (b x y z : X) (T : Finset X)
    (rev : ∀ g : G, g • z = y → g • x ∈ T) :
    ∑ u ∈ T, share G b x y z u = if y ∈ orbit G z then weight G b x else 0 := by
  by_cases j : y ∈ orbit G z
  · rw [ite_eq_left j]
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp j
    have e : (↑(T.filter (joins G x (g • z) z)) : Set X) =
        orbit (stabilizer G (g • z)) (g • x) := by
      ext u
      rw [Finset.mem_coe, Finset.mem_filter, ← joins_iff]
      exact and_iff_right_of_imp (by rintro ⟨k, rfl, hk⟩; exact rev k hk)
    have c : ((T.filter (joins G x (g • z) z)).card : ℚ) = count G z x := by
      rw [← count_smul G g, count_orbit, Nat.card_coe_set_eq, ← e, Set.ncard_coe_finset]
    unfold share
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, c,
      mul_div_cancel₀ _ (h.positive _ _).ne']
  rw [ite_eq_right j]
  apply Finset.sum_eq_zero
  intro u _
  exact ite_eq_right (by rintro ⟨g,_,hg⟩; exact j (mem_orbit_iff.mpr ⟨g,hg⟩))

open scoped Classical in
theorem reverse_count (h : FiniteSuborbits G X) (b : X)
    (inv : ∀ (g : G) (x : X), weight G b (g • x) = weight G b x)
    (x y : X) (S T : Finset X)
    (rev : ∀ z ∈ S, ∀ g : G, g • z = y → g • x ∈ T)
    (fwd : ∀ u ∈ T, ∀ g : G, g • u = x → g • y ∈ S) :
    (∑ z ∈ S, if y ∈ orbit G z then weight G b x else 0) =
    ∑ u ∈ T, if x ∈ orbit G u then weight G b y else 0 := by
  calc
    _ = ∑ z ∈ S, ∑ u ∈ T, share G b x y z u :=
      Finset.sum_congr rfl fun z hz => (h.share_sum b x y z T (rev z hz)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [h.share_symm b inv x y]
      exact h.share_sum b y x u S (fwd u hu)

end FiniteSuborbits
end
end ACSP.ClassSet
