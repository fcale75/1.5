import ACSP.RationalMove

/-!
# The local conditions on the smaller subgroup in Proposition 4.1

Given the neighborhoods from Detection.prepare, it suffices to realize
the indicated rational commutator, one local element near the torus
element, and one root at the same place. The conclusion is nonvanishing
in the quotient by all invariant characters of the smaller kernel.
-/
namespace ACSP.Detection
open Kernel
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {E A F B L k : Type*} [Group E] [Group A] [Group F] [Group B] [Group L]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup F]
    [Field k] {p : E →* A} {q : F →* B} {φ : F →* E}

/-- L is a local direct factor of the smaller adelic group B. -/
structure Factor (L B : Type*) [Group L] [Group B] where
  incl : L →* B
  proj : B →* L
  left : ∀ x, proj (incl x) = x
  apart : ∀ x y, proj y = 1 → Commute (incl x) y

omit [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup F] in
theorem maps_kernel {ψ : B →* A} (square : ∀ a, p (φ a) = ψ (q a)) :
    q.ker ≤ (p.comp φ).ker := by
  intro a ha
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,square,MonoidHom.mem_ker.mp ha,map_one]

/-- Only the projected condition on the root is required. No simultaneous
choice of lifts inside all the arithmetic completions is assumed. -/
theorem detects [Group.IsPerfect L] {f : V p.ker k}
    {K : Subgroup A} {U : Set A} {Z : Set E} {m : ℕ} (test : Test f K U Z m)
    (cont : Continuous φ) (ψ : B →* A) (square : ∀ a, p (φ a) = ψ (q a))
    (onto : Function.Surjective q) (v : Factor L B) (a : F) (ha : φ a ∈ Z)
    (near : ∃ t : L, ψ (v.incl t) ∈ U)
    (root : ∃ r : L, r^m = v.proj (q a) ∧ ψ (v.incl r) ∈ K) :
    (invariants F q.ker k).mkQ (restriction f cont (maps_kernel square)) ≠ 0 := by
  let D := v.incl.range.comap q
  let j := D.subtype
  let r := v.proj.comp (q.comp j)
  have lift (x : L) : ∃ y : D, q (j y) = v.incl x := by
    obtain ⟨y,e⟩ := onto (v.incl x)
    exact ⟨⟨y,⟨x,e.symm⟩⟩,e⟩
  have surj : Function.Surjective r := by
    intro x
    obtain ⟨y,e⟩ := lift x
    exact ⟨y,by change v.proj (q (j y)) = x; rw [e,v.left]⟩
  have ker (y : D) (h : r y = 1) : q (j y) = 1 := by
    obtain ⟨x,hx⟩ := (show q (j y) ∈ v.incl.range from y.property)
    change v.proj (q (j y)) = 1 at h
    rw [← hx,v.left] at h
    rw [← hx,h,map_one]
  obtain ⟨t,ht⟩ := near
  obtain ⟨z,pow,hz⟩ := root
  obtain ⟨u,hu⟩ := lift t
  obtain ⟨w,hw⟩ := lift z
  have comm (y : D) : Commute (q (j y)) (q (((j w)^m)⁻¹*a)) := by
    obtain ⟨x,hx⟩ := (show q (j y) ∈ v.incl.range from y.property)
    rw [← hx]
    apply v.apart
    rw [map_mul,map_inv,map_pow,hw,map_mul,map_inv,map_pow,v.left,pow,inv_mul_cancel]
  intro zero
  have fixed := (Submodule.Quotient.mk_eq_zero _).mp zero
  apply restriction_noninvariant test cont (maps_kernel square) j r surj ker u w a
    (by rw [square,hu]; exact ht) (by rw [square,hw]; exact hz) ha comm
  intro g x
  have h := congrArg (fun y : V q.ker k => y.val x) (fixed g⁻¹)
  simp only [onV_apply,inv_inv] at h
  exact h

end ACSP.Detection
