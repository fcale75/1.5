import ACSP.ThetaLevel

/-!
# Adjoining an involution to a compact open level

Intersect the initial subgroup with its conjugate first. The enlarged
subgroup then consists of at most two cosets, even if the original
subgroup at the primes over two was not stable under the reflection.
-/
namespace ACSP.Arithmetic.ReflectionLevel
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : OpenSubgroup G) {r : G} (hr : r⁻¹ = r)

def small (V : OpenSubgroup G) (r : G) : OpenSubgroup G :=
  V ⊓ { toSubgroup := V.toSubgroup.comap (MulAut.conj r).toMonoidHom
        isOpen' := V.isOpen.preimage (continuous_const.mul continuous_id |>.mul continuous_const) }

theorem small_iff (r x : G) : x ∈ small V r ↔ x ∈ V ∧ r * x * r⁻¹ ∈ V := Iff.rfl

include hr in
theorem conj {x : G} (h : x ∈ small V r) : r * x * r⁻¹ ∈ small V r := by
  rw [small_iff] at h ⊢
  refine ⟨h.2,?_⟩
  have a : r*r = 1 := by simpa only [hr] using inv_mul_cancel r
  rw [hr,← mul_assoc,← mul_assoc,a,one_mul,mul_assoc,a,mul_one]
  exact h.1

def level (hr : r⁻¹ = r) : OpenSubgroup G where
  carrier := {x | x ∈ small V r ∨ r⁻¹*x ∈ small V r}
  one_mem' := Or.inl (small V r).one_mem
  mul_mem' := by
    intro x y a b
    have shift (h : x ∈ small V r) : r⁻¹*x*r ∈ small V r := by
      simpa only [hr] using conj V hr h
    rcases a with a|a <;> rcases b with b|b
    · exact Or.inl ((small V r).mul_mem a b)
    · right
      rw [← mul_assoc,← mul_inv_cancel_right (r⁻¹*x) r,mul_assoc]
      exact (small V r).mul_mem (shift a) b
    · right
      rw [← mul_assoc]
      exact (small V r).mul_mem a b
    · left
      have h := (small V r).mul_mem (conj V hr a) b
      rwa [mul_inv_cancel_left,mul_assoc,← mul_assoc r⁻¹,
        show r⁻¹*r⁻¹ = 1 by simpa only [hr] using inv_mul_cancel r,one_mul] at h
  inv_mem' := by
    intro x h
    rcases h with h|h
    · exact Or.inl ((small V r).inv_mem h)
    right
    have a := conj V hr ((small V r).inv_mem h)
    rw [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right] at a
    rwa [hr]
  isOpen' := (small V r).isOpen.union
    ((small V r).isOpen.preimage (continuous_const.mul continuous_id))

theorem le (hr : r⁻¹ = r) : small V r ≤ level V hr := fun _ h => Or.inl h

theorem mem (hr : r⁻¹ = r) : r ∈ level V hr :=
  Or.inr (by rw [inv_mul_cancel]; exact (small V r).one_mem)

theorem compact (hr : r⁻¹ = r) (cp : IsCompact (V : Set G)) :
    IsCompact (level V hr : Set G) := by
  have c : IsCompact (small V r : Set G) :=
    cp.of_isClosed_subset (small V r).isClosed (fun _ h => h.1)
  have e : (level V hr : Set G) = (small V r : Set G) ∪ (fun x => r*x) '' (small V r : Set G) := by
    ext x
    exact or_congr Iff.rfl ⟨fun a => ⟨r⁻¹*x,a,mul_inv_cancel_left _ _⟩,
      fun ⟨y,hy,h⟩ => (show r⁻¹*x = y by rw [← h,inv_mul_cancel_left]).symm ▸ hy⟩
  rw [e]
  exact c.union (c.image (continuous_const.mul continuous_id))

end
end ACSP.Arithmetic.ReflectionLevel
