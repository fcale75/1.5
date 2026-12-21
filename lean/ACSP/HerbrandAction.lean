import ACSP.HerbrandPermutation
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Computing the two maps on a family permuted by a cyclic group -/
namespace ACSP.Herbrand
open Finset MulAction
open scoped Classical
noncomputable section
local notation "Z" => Multiplicative ℤ
variable {X Y G : Type} [Group G] [MulAction G X] {q : X → Y} {e : Y → ℕ}

structure Fibers (G : Type) [Group G] [MulAction G X] (q : X → Y) (e : Y → ℕ) : Prop where
  onto : Function.Surjective q
  orbit : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y
  size : ∀ x, Nat.card (stabilizer G x) = e (q x)

variable [Fintype G] [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] [Fintype G] in
theorem Fibers.positive (h : Fibers G q e) (y : Y) [Finite G] : e y ≠ 0 := by
  obtain ⟨x,rfl⟩ := h.onto y
  rw [← h.size]
  exact Nat.card_pos.ne'

omit [Fintype X] [Fintype Y] in
theorem Fibers.orbits (h : Fibers G q e) {g : G} (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    Orbits q (MulAction.toPerm g⁻¹) := by
  refine ⟨h.onto,fun x => ((h.orbit x _).mpr ⟨g⁻¹,rfl⟩).symm,?_⟩
  intro x y eq
  obtain ⟨a,rfl⟩ := (h.orbit _ _).mp eq
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a⁻¹))
  refine ⟨n,?_⟩
  change ((MulAction.toPermHom G X) g⁻¹ ^ n) x = a • x
  rw [← map_pow,inv_pow,hn,inv_inv]
  rfl

omit [Fintype X] [Fintype Y] in
theorem Fibers.count (h : Fibers G q e) (x y : X) (eq : q x = q y) :
    #{a : G | a • x = y} = e (q x) := by
  obtain ⟨b,rfl⟩ := (h.orbit _ _).mp eq
  let f : stabilizer G x ≃ {a : G // a • x = b • x} :=
    { toFun := fun a => ⟨b * a.val,by rw [mul_smul,mem_stabilizer_iff.mp a.property]⟩
      invFun := fun a => ⟨b⁻¹ * a.val,mem_stabilizer_iff.mpr (by rw [mul_smul,a.property,inv_smul_smul])⟩
      left_inv := fun a => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun a => Subtype.ext (mul_inv_cancel_left _ _) }
  rw [← h.size,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  exact Nat.card_congr f.symm

omit [Fintype Y] in
theorem Fibers.compute (h : Fibers G q e) (u : X → Z) :
    permNorm q e u = ∏ a : G, fun x => u (a • x) := by
  funext x
  change (∏ y with q y = q x, u y) ^ e (q x) = _
  rw [Finset.prod_apply,← Finset.prod_fiberwise_of_maps_to' (g := fun a : G => a • x)
    (s := univ) (t := univ) (fun _ _ => mem_univ _) u,← Finset.prod_pow,Finset.prod_filter]
  apply prod_congr rfl
  intro y _
  by_cases hy : q y = q x
  · rw [ite_eq_left hy,prod_const,h.count _ _ hy.symm]
  have empty : (univ.filter fun a : G => a • x = y) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun a ha => hy ((h.orbit _ _).mpr ⟨a,(mem_filter.mp ha).2⟩).symm
  rw [ite_eq_right hy,empty,prod_empty]

variable {A : Type} [CommGroup A]

def evaluate (v : X → A) : (X → Z) →* A where
  toFun u := ∏ x, v x ^ (u x).toAdd
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add,prod_mul_distrib]

theorem evaluate_single (v : X → A) (x : X) (t : Z) :
    evaluate v (single x t) = v x ^ t.toAdd := by
  change (∏ y, v y ^ (single x t y).toAdd) = _
  rw [prod_eq_single x]
  · simp [single_apply]
  · intro y _ ne
    simp [single_apply,ne]
  · simp

omit [Fintype G] in
theorem evaluate_shift (v : X → A) (a : G) (f : A →* A) (act : ∀ x, f (v x) = v (a • x))
    (u : X → Z) : evaluate v (fun x => u (a⁻¹ • x)) = f (evaluate v u) := by
  change (∏ x, v x ^ (u (a⁻¹ • x)).toAdd) = f (∏ x, v x ^ (u x).toAdd)
  rw [map_prod]
  symm
  apply Fintype.prod_equiv (MulAction.toPerm a)
  intro x
  rw [map_zpow,act,MulAction.toPerm_apply,inv_smul_smul]

omit [Fintype Y] in
theorem evaluate_norm (h : Fibers G q e) (v : X → A) (f : G → A →* A)
    (act : ∀ a x, f a (v x) = v (a • x)) (u : X → Z) :
    evaluate v (permNorm q e u) = ∏ a, f a (evaluate v u) := by
  rw [h.compute,map_prod]
  symm
  apply Fintype.prod_equiv (Equiv.inv G)
  exact fun a => (evaluate_shift v a (f a) (act a) u).symm

omit [Fintype G] in
theorem evaluate_difference (v : X → A) (a : G) (f : A →* A)
    (act : ∀ x, f (v x) = v (a • x)) (u : X → Z) :
    evaluate v (permDiff (MulAction.toPerm a⁻¹) u) = evaluate v u / f (evaluate v u) := by
  change evaluate v (u / fun x => u (a⁻¹ • x)) = _
  rw [map_div,evaluate_shift v a f act]

end
end ACSP.Herbrand
