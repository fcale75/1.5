import ACSP.Generation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The essential simple submodule in Lemma 3.3

Only the Levi and upper shears are needed to force a nonzero subspace
to contain all even test functions vanishing at zero.
-/
namespace ACSP.Weil
open Generation Axis Projection Filter Topology
variable {k P X : Type*} [Field k] [CharP k 2] [Field P] [AddCommGroup X]
    [TopologicalSpace X] [Module P X]

omit [TopologicalSpace X] in
theorem move (P : Type*) [Field P] [Module P X] {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a : X ≃ₗ[P] X, a x = y := by
  let f := LinearEquiv.toSpanNonzeroSingleton P X x hx
  let g := LinearEquiv.toSpanNonzeroSingleton P X y hy
  obtain ⟨a,ha⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  have e := ha (f 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e
  exact ⟨a, by simpa [f,g] using e.symm⟩

variable {W : Submodule k (X → k)}

omit [TopologicalSpace X] in
theorem even_vector (nz : W ≠ ⊥) (reflect : ∀ f ∈ W, (fun x => f (-x)) ∈ W) :
    ∃ f ∈ W, f ≠ 0 ∧ ∀ x, f (-x) = f x := by
  obtain ⟨f,hf,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  by_cases even : ∀ x, f (-x) = f x
  · exact ⟨f,hf,nonzero,even⟩
  refine ⟨_, W.add_mem (reflect f hf) hf, ?_, fun x => by simp [add_comm]⟩
  intro zero
  apply even
  intro x
  exact CharTwo.add_eq_zero.mp (congrFun zero x)

variable [NeBot (𝓝[≠] (0 : X))]

omit [CharP k 2] in
theorem nonzero_off_origin {f : X → k} (lc : IsLocallyConstant f) (nz : f ≠ 0) :
    ∃ x : X, x ≠ 0 ∧ f x ≠ 0 := by
  by_cases h : f 0 = 0
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
    exact ⟨x,fun e => hx (e ▸ h),hx⟩
  have near := (lc.eventually_eq 0).filter_mono
    (nhdsWithin_le_nhds (s := {(0 : X)}ᶜ))
  have punct : ∀ᶠ x in 𝓝[≠] (0 : X), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,hx,e⟩ := (punct.and near).exists
  exact ⟨x,hx,fun eq => h (e.symm.trans eq)⟩

/-- Every nonzero subspace of test functions stable under these operations
contains the indicated submodule. -/
theorem essential (nz : W ≠ ⊥) (lc : ∀ f ∈ W, IsLocallyConstant f)
    (cp : ∀ f ∈ W, IsCompact (Function.support f))
    (levi : ∀ a : X ≃ₗ[P] X, ∀ f ∈ W, f ∘ a ∈ W)
    (sep : Separates W) : space k X true ≤ W := by
  obtain ⟨g,hg,ng,eg⟩ := even_vector nz (levi (LinearEquiv.neg P))
  obtain ⟨y,ny,gy⟩ := nonzero_off_origin (lc g hg) ng
  rintro f ⟨hf,c,e,z⟩
  apply patch sep hf c e
  intro x hx
  have nx : x ≠ 0 := by rintro rfl; exact hx (z rfl)
  obtain ⟨a,ha⟩ := move P nx ny
  have h := levi a g hg
  exact ⟨_,h,lc _ h,cp _ h, fun t => by simp [eg], by simpa [ha] using gy⟩

/-- In particular every nonzero stable subspace of the core is the core. -/
theorem irreducible (nz : W ≠ ⊥) (sub : W ≤ space k X true)
    (levi : ∀ a : X ≃ₗ[P] X, ∀ f ∈ W, f ∘ a ∈ W)
    (sep : Separates W) : W = space k X true :=
  le_antisymm sub (essential nz (fun _ h => (sub h).1)
    (fun _ h => (sub h).2.1) levi sep)

variable {ι : Type*} [TopologicalSpace P] [NeBot (𝓝[≠] (0 : ι → P))]

theorem essential_of_shears {V : Submodule k ((ι → P) → k)} (nz : V ≠ ⊥)
    (lc : ∀ f ∈ V, IsLocallyConstant f)
    (cp : ∀ f ∈ V, IsCompact (Function.support f))
    (levi : ∀ a : (ι → P) ≃ₗ[P] (ι → P), ∀ f ∈ V, f ∘ a ∈ V)
    (ψ : Multiplicative P →* kˣ) (nontrivial : ∃ t : P, ψ (.ofAdd t) ≠ 1)
    (shears : ∀ (a : P) (i j : ι), Acts V (fun x => (ψ (.ofAdd (a * (x i * x j))) : k))) :
    space k (ι → P) true ≤ V :=
  essential nz lc cp levi (shear_separates ψ nontrivial shears)

end ACSP.Weil
