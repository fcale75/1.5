import ACSP.CartierPerfectTest

/-! # A first-order criterion with no group law

Over a finite local augmented algebra, if two points agree on the
coefficients of a tensor, their equalizer is a subalgebra containing
those coefficients. A proper such subalgebra would annihilate a
nonzero tangent vector. No multiplicativity of the tensor is required. -/
namespace ACSP.Inversion.Cartier
open Module TensorProduct IsLocalRing
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [IsLocalRing R]
    (p : R →ₐ[k] k) (z : R ⊗[k] R)
set_option maxHeartbeats 1200000

theorem tangent_generates (S : Subalgebra k R)
    (h : ∀ f : R →ₗ[k] k, Tangent p f → (∀ a ∈ S, f a = 0) → f = 0) :
    ∀ x : R, x ∈ S := by
  have hm := RingHom.ker_isMaximal_of_surjective p.toRingHom
    (show Function.Surjective p from fun a => ⟨algebraMap k R a,p.commutes a⟩)
  let I := Ideal.jacobson (⊥ : Ideal R)
  have res (x : R) : p x = 0 ↔ x ∈ I := by
    rw [show I = maximalIdeal R from jacobson_eq_maximalIdeal _ bot_ne_top,
      ← IsLocalRing.eq_maximalIdeal hm]
    rfl
  obtain ⟨n,_,nil⟩ := FiniteKernel.exists_bound k R
  intro x
  by_contra hx
  have ne : S.toSubmodule.mkQ x ≠ 0 := fun eq =>
    hx ((Submodule.Quotient.mk_eq_zero S.toSubmodule).mp eq)
  obtain ⟨l,hl⟩ := Projective.exists_dual_ne_zero k ne
  let f := l.comp S.toSubmodule.mkQ
  have vanish : ∀ a ∈ S.toSubmodule, f a = 0 := by
    intro a ha
    change l (Submodule.Quotient.mk a) = 0
    rw [(Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr ha,map_zero]
  have zero : f = 0 := by
    apply tangent_separates p I res S.toSubmodule S.one_mem
      (fun _ x _ y => S.mul_mem x y) h (2^n) f vanish
    intro a _ b hb
    have h' : b ∈ I^(2^n) := Ideal.pow_le_pow_right (Nat.le_succ _) hb
    rw [show I^(2^n) = ⊥ from nil,Ideal.mem_bot] at h'
    rw [h',mul_zero,map_zero]
  exact hl (DFunLike.congr_fun zero x)

theorem distinct_of_first_order
    (test : ∀ f : R →ₗ[k] k, Tangent p f → contract f z = 0 → f = 0) :
    distinctCharacters z := by
  intro A _ _ x y eq
  have same : character z x = character z y := eq (A ⊗[k] R) includeLeft includeRight
  apply AlgHom.ext
  apply tangent_generates p (AlgHom.equalizer x y)
  intro f df van
  apply test f df
  apply contract_zero
  intro g
  apply van
  change x (second g z) = y (second g z)
  rw [← coefficient z x g,← coefficient z y g,same]

theorem infinitesimal_iff :
    distinctCharacters z ↔
      ∀ f : R →ₗ[k] k, Tangent p f → contract f z = 0 → f = 0 :=
  ⟨fun h f df => derivative z p h.injective f df.leibniz,distinct_of_first_order p z⟩

end
end ACSP.Inversion.Cartier
