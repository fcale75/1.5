import ACSP.SmoothTensorFactor

/-! # A simple quotient of local translates embeds into the local constituent

Extend the kernel to a maximal invariant subspace of the whole
representation avoiding the chosen generator. In the resulting
quotient every surviving copy of the constituent contains that generator.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

open Frequency Generation
variable {x : X} (Q : SimpleQuotient (π.comp v.incl) x)
local notation "C" => cyclic (π.comp v.incl) x
local notation "V" => (cyclic (π.comp v.incl) x ⧸ Q.N)

theorem local_quotient_embedding
    (simple : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (cover : copies v π τ = ⊤) :
    ∃ j : (V) →ₗ[K] E, Function.Injective j ∧ ∀ g y, j (Q.σ g y) = τ g (j y) := by
  let μ := π.comp v.incl
  let Z := Q.N.map (C).subtype
  have miss : x ∉ Z := by
    rintro ⟨y,hy,eq⟩
    apply Q.nz
    rw [show generator μ x = y from Subtype.ext eq.symm]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hy
  have st : Stable μ Z := by
    rintro g _ ⟨y,hy,rfl⟩
    refine ⟨⟨μ g y.val,orbit_stable μ x g y.val y.property⟩,?_,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero Q.N).mp
    change Q.N.mkQ _ = 0
    rw [← Q.act,show Q.N.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hy,map_zero]
  obtain ⟨M,T,sub,nz,act,ess⟩ := quotient_avoiding μ x Z miss st
  obtain ⟨f,eq,w,nw⟩ : ∃ f : E →ₗ[K] X, (∀ g y, f (τ g y) = μ g (f y)) ∧
      ∃ w, M.mkQ (f w) ≠ 0 := by
    by_contra! no
    have le : copies v π τ ≤ M.mkQ.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,_,eq,w,rfl⟩
      exact no f eq w
    exact nz (le (show x ∈ copies v π τ by rw [cover]; trivial))
  let a := M.mkQ.comp f
  have equiv (g : G) (y : E) : a (τ g y) = T g (a y) := by
    simp only [a,LinearMap.comp_apply,act,eq]
  have inj : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ne
    have stable : Stable τ a.ker := by
      intro g y hy
      rw [LinearMap.mem_ker,equiv,LinearMap.mem_ker.mp hy,map_zero]
    exact nw (LinearMap.mem_ker.mp (show w ∈ a.ker by rw [simple _ stable ne]; trivial))
  have invariant : ∀ g y, y ∈ a.range → T g y ∈ a.range := by
    rintro g _ ⟨y,rfl⟩
    exact ⟨_,equiv g y⟩
  have hit := ess a.range invariant _ ⟨w,rfl⟩ nw
  have le : (C) ≤ a.range.comap M.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change M.mkQ (μ g x) ∈ a.range
    rw [← act]
    exact invariant g _ hit
  let b : (V) →ₗ[K] (X ⧸ M) := Q.N.liftQ (M.mkQ.comp (C).subtype)
    (fun y hy => (Submodule.Quotient.mk_eq_zero M).mpr (sub ⟨y,hy,rfl⟩))
  have mem (y : V) : b y ∈ a.range := by
    obtain ⟨y,rfl⟩ := Q.N.mkQ_surjective y
    exact le y.property
  let j := (LinearEquiv.ofInjective a inj).symm.toLinearMap.comp (b.codRestrict a.range mem)
  have back (y : V) : a (j y) = b y := LinearEquiv.ofInjective_symm_apply a (h := inj) _
  have intertwine (g : G) (y : V) : j (Q.σ g y) = τ g (j y) := by
    apply inj
    rw [back,equiv,back]
    obtain ⟨y,rfl⟩ := Q.N.mkQ_surjective y
    rw [Q.act]
    exact (act g y.val).symm
  refine ⟨j,equivariant_injective Q.irreducible j intertwine (Q.N.mkQ (generator μ x)) ?_,intertwine⟩
  intro zero
  apply nz
  have e := back (Q.N.mkQ (generator μ x))
  rw [zero,map_zero] at e
  exact e.symm

end
end ACSP.ClassSet
