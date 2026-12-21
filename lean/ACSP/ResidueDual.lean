import ACSP.TwistedTrace
import ACSP.ResidueConjugacy

/-!
# Duality for the residue representations at a place over two

It suffices to compare the squares of the group elements. This
removes the need to treat traces of elements of even order by a
separate character theory.
-/
namespace ACSP.SimpleTrace
open Module Representation
noncomputable section
variable {G k V W : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {α β : k →+* k}
    [RingHomInvPair α β] [RingHomInvPair β α]
    (ρ : Representation k G V) (σ : Representation k G W)

theorem trace_conjugate {g h : G} (c : IsConj g h) :
    LinearMap.trace k V (ρ g) = LinearMap.trace k V (ρ h) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp c
  rw [map_mul ρ,map_mul ρ,LinearMap.trace_mul_cycle,← map_mul ρ,inv_mul_cancel,map_one,one_mul]

variable [Nontrivial V] [IsIrreducible ρ]
    (e : V ≃ₛₗ[α] W) (p : G ≃* G) (eq : ∀ g x, e (ρ (p g) x) = σ g (e x))

include eq in
theorem twist_simple : IsIrreducible σ := by
  have := e.toEquiv.symm.nontrivial
  apply irreducible
  intro L st nz
  let A : Subrepresentation ρ := {
    toSubmodule := L.comap e.toLinearMap
    apply_mem_toSubmodule := by
      intro g x hx
      obtain ⟨h,rfl⟩ := p.surjective g
      change e (ρ (p h) x) ∈ L
      rw [eq]
      exact st _ _ hx }
  have nzA : A ≠ ⊥ := by
    intro z
    obtain ⟨y,hy,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    obtain ⟨x,rfl⟩ := e.surjective y
    have h : x ∈ A.toSubmodule := hy
    rw [z] at h
    exact ne ((show x = 0 from h) ▸ map_zero e)
  have top := (IsSimpleOrder.eq_bot_or_eq_top A).resolve_left nzA
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := e.surjective y
  change x ∈ A.toSubmodule
  rw [top]
  exact Submodule.mem_top

variable [FiniteDimensional k V] [CharP k 2] [IsAlgClosed k]

include eq in
theorem twist_dual (f : ℕ) (coeff : ∀ x, α x = x ^ (2^f : ℕ))
    (conj : ∀ g : G, IsConj ((p g ^ (2^f : ℕ))^2) ((g⁻¹)^2)) :
    ∃ u : Dual k V ≃ₗ[k] W, ∀ g φ, u (φ.comp (ρ g⁻¹)) = σ g (u φ) := by
  have := twist_simple ρ σ e p eq
  have : FiniteDimensional k W := Module.Finite.of_surjective e.toLinearMap e.surjective
  apply dual_of_traces ρ σ
  intro g
  rw [semilinear e _ _ (eq g),coeff,← power,← map_pow]
  apply frobenius_inj k 2
  rw [frobenius_def,frobenius_def,← square,← square,← map_pow,← map_pow]
  exact trace_conjugate ρ (conj g).symm

/-- The norm-one group of the quadratic residue extension has
exponent dividing Q+1. -/
theorem norm_one (Q : ℕ) (exponent : ∀ g : G, g^(Q+1) = 1) (g : G) :
    IsConj ((g^Q)^2) ((g⁻¹)^2) := by
  have h : g ^ Q = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,exponent])
  rw [h]

theorem split {F : Type} [Field F] [Fintype F] [CharP F 2]
    (p : MulAut (Matrix.SpecialLinearGroup (Fin 2) F)) (inner : ∀ g, IsConj (p g) g)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    IsConj ((p g ^ Fintype.card F)^2) ((g⁻¹)^2) :=
  ((IsConj.pow 2 (IsConj.pow _ (inner g)))).trans (conjugate_power g)

end
end ACSP.SimpleTrace
