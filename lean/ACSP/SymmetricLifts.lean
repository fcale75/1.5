import ACSP.ThetaDefect
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Symmetric lifts in characteristic two

Restrict the theta group to the odd torsion. Inversion acts above
inversion on the quotient and fixes the scalars. There is exactly
one lift of each point which it takes to its inverse.
-/
namespace ACSP.Inversion.ThetaExtension
noncomputable section

variable {k T K : Type} [Field k] [Group T] [Group K] {E : ThetaExtension k T K}

structure Symmetry (E : ThetaExtension k T K) where
  onto : Function.Surjective E.q
  s : T →* T
  fix : ∀ t, s (E.scalar t) = E.scalar t
  over : ∀ x, E.q (s x) = (E.q x)⁻¹

theorem compare (E : ThetaExtension k T K) {x y : T} (h : E.q x = E.q y) :
    ∃ t, x = E.scalar t * y := by
  obtain ⟨t,ht⟩ := (E.exactness (x * y⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨t,by rw [ht, inv_mul_cancel_right]⟩

namespace Symmetry
variable (S : E.Symmetry)

theorem square_injective [CharP k 2] {x y : kˣ} (h : x^2 = y^2) : x = y := by
  have e := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at e
  apply Units.ext
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
  · exact a
  · rwa [CharTwo.neg_eq] at a

theorem square_surjective [IsAlgClosed k] (x : kˣ) : ∃ t : kˣ, t^2 = x := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq x.val (by decide : 0 < 2)
  have ne : t ≠ 0 := by rintro rfl; exact x.ne_zero (by simp [← h])
  exact ⟨Units.mk0 t ne, Units.ext ((Units.val_pow_eq_pow_val _ 2).trans h)⟩

theorem rescale (γ : T) (c : kˣ) :
    S.s (E.scalar c * γ) * (E.scalar c * γ) = E.scalar (c^2) * (S.s γ * γ) := by
  rw [map_mul, S.fix, (E.central c (S.s γ)).symm.mul_mul_mul_comm, sq, map_mul]

theorem exists_lift [IsAlgClosed k] (x : K) :
    ∃ γ, E.q γ = x ∧ S.s γ = γ⁻¹ := by
  obtain ⟨γ,hγ⟩ := S.onto x
  obtain ⟨c,hc⟩ := (E.exactness (S.s γ * γ)).mp (by rw [map_mul, S.over, inv_mul_cancel])
  obtain ⟨t,ht⟩ := square_surjective c⁻¹
  refine ⟨E.scalar t * γ, ?_, ?_⟩
  · rw [map_mul, (E.exactness _).mpr ⟨t,rfl⟩, one_mul, hγ]
  · apply eq_inv_of_mul_eq_one_left
    rw [S.rescale, ht, ← hc, ← map_mul, inv_mul_cancel, map_one]

theorem unique [CharP k 2] {γ δ : T} (h : E.q γ = E.q δ)
    (hγ : S.s γ = γ⁻¹) (hδ : S.s δ = δ⁻¹) : γ = δ := by
  obtain ⟨t,rfl⟩ := E.compare h
  have e := S.rescale δ t
  rw [hγ, inv_mul_cancel, hδ, inv_mul_cancel, mul_one] at e
  have ht : t = 1 := square_injective (E.inj (by rw [one_pow, map_one, e]))
  rw [ht, map_one, one_mul]

variable [IsAlgClosed k]

def lift (x : K) : T := (S.exists_lift x).choose

theorem projects (x : K) : E.q (S.lift x) = x := (S.exists_lift x).choose_spec.1

theorem symmetric (x : K) : S.s (S.lift x) = (S.lift x)⁻¹ := (S.exists_lift x).choose_spec.2

variable [CharP k 2]

theorem eq_lift {x : K} {γ : T} (h : E.q γ = x) (hs : S.s γ = γ⁻¹) :
    γ = S.lift x :=
  S.unique (h.trans (S.projects x).symm) hs (S.symmetric _)

theorem one : S.lift 1 = 1 :=
  (S.eq_lift (map_one E.q) (by rw [map_one, inv_one])).symm

theorem law (x y : K) (r : kˣ)
    (comm : S.lift x * S.lift y = E.scalar (r^2) * (S.lift y * S.lift x)) :
    S.lift x * S.lift y = E.scalar r * S.lift (x*y) := by
  obtain ⟨c,hc⟩ := E.compare (x := S.lift x * S.lift y) (y := S.lift (x*y))
    (by rw [map_mul, S.projects, S.projects, S.projects])
  have rev : S.lift y * S.lift x = E.scalar c⁻¹ * S.lift (x*y) := by
    have e := congrArg (fun a => (S.s a)⁻¹) hc
    simp only [map_mul, S.fix, S.symmetric, mul_inv_rev, inv_inv] at e
    rw [map_inv, (E.central _ _).inv_left.eq]
    exact e
  have e : E.scalar (r^2) = E.scalar (c^2) := by
    apply mul_right_cancel (b := S.lift y * S.lift x)
    rw [← comm, hc, rev, ← mul_assoc, ← map_mul, sq c, mul_inv_cancel_right]
  rw [hc, square_injective (E.inj e)]

/-- The graph of pullback includes all choices of point above a given
point. It is single valued once that point upstairs is fixed. -/
structure Pullback {U L : Type} [Group U] [Group L] {F : ThetaExtension k U L}
    (S : E.Symmetry) (S' : F.Symmetry) where
  graph : Subgroup (T × U)
  equivariant : ∀ γ δ, (γ,δ) ∈ graph → (S.s γ,S'.s δ) ∈ graph
  unique : ∀ γ δ η, (γ,δ) ∈ graph → (γ,η) ∈ graph → F.q δ = F.q η → δ = η

namespace Pullback
variable {U L : Type} [Group U] [Group L] {F : ThetaExtension k U L}
    {S : E.Symmetry} {S' : F.Symmetry} (P : Pullback S S')

def Over (x : K) (y : L) : Prop :=
  ∀ γ, E.q γ = x → ∃ δ, F.q δ = y ∧ (γ,δ) ∈ P.graph

theorem lifts {x : K} {y : L} (h : P.Over x y) :
    (S.lift x,S'.lift y) ∈ P.graph := by
  obtain ⟨δ,hδ,e⟩ := h _ (S.projects x)
  have inv : ((S.lift x)⁻¹,δ⁻¹) ∈ P.graph := P.graph.inv_mem e
  have s := P.equivariant _ _ e
  rw [S.symmetric] at s
  have sym := P.unique _ _ _ s inv (by rw [S'.over, map_inv])
  rwa [← S'.eq_lift hδ sym]

end Pullback
end Symmetry
end
end ACSP.Inversion.ThetaExtension
