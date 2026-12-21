import ACSP.SplitBall
import ACSP.OddDivision

/-!
# Excluding a character at the second place

The test uses a compact subgroup N and one element u. A simultaneous
eigenfunction is constant on each coset of N, and translation by u
multiplies it by a fixed scalar different from one. Compare the two
cosets for the image of the generating ball.
-/
namespace ACSP
open Hecke Generation Filter Topology
noncomputable section

variable {k A G T Y N : Type} [Field k] [Group A] [Group G] [Group T]
    [AddCommGroup Y] [Module k Y] [TopologicalSpace T]
    {e : T →* A} {i : G →* T} {u : T} {Γ : Subgroup A} {ε : A → Bool}
    {j : N → T} {ω : G →* Y ≃ₗ[k] Y} {φ : Y} {Δ : Subgroup T}

def UnaryExclusion (Δ : Subgroup T) (i : G →* T) (j : N → T) (u : T) (a : k)
    (ω : G →* Y ≃ₗ[k] Y) : Prop :=
  ∀ f : Y →ₗ[k] T → k, (∀ y, IsLocallyConstant (f y)) →
    (∀ y δ, δ ∈ Δ → ∀ t, f y (δ*t) = f y t) →
    (∀ g y t, f (ω g y) t = f y (t*i g)) →
    (∀ y t z, f y (t*j z) = f y t) → (∀ y t, f y (t*u) = a * f y t) →
    ∀ y, f y 1 = 0

namespace ClassSet
variable [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    [TotallyDisconnectedSpace N] [TopologicalSpace A] [IsTopologicalGroup A]
    {P : Type} [Field P] [TopologicalSpace P] [CharP k 2]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    {θ : Bool → G ≃* G} {H : Subgroup G}

def CosetLevels (k : Type) [Field k] (e : T →* A) (i : G →* T) (j : N → T)
    (u : T) (Γ : Subgroup A) (Δ : Subgroup T) (H : Subgroup G)
    (ε : A → Bool) (θ : Bool → G ≃* G) : Prop :=
  ∀ b : T → k, IsLocallyConstant b → (∀ δ ∈ Δ, ∀ t, b (δ*t) = b t) →
    (∀ h ∈ H, ∀ t, b (t*i h) = b t) →
    ∃ (U : Subgroup A) (x : A → k), Extends e Γ U b x ∧ IsOpen (U : Set A) ∧
      Conjugations e U i H ε θ ∧ Nonempty (SplitInput k e i j u Γ U ε)

theorem split_unary (pair : Marks.Pair P (twists ω θ))
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε)
    (levels : CosetLevels k e i j u Γ Δ H ε θ)
    (orders : ∀ L : OpenNormalSubgroup N, (Nat.card (N ⧸ L.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (gen : Cyclic ω φ) (ball : ∀ h ∈ H, ω h φ = φ) {a : k} (na : a ≠ 1) :
    UnaryExclusion Δ i j u a ω := by
  intro f sm rat eqv fix eigen
  have sph (h : G) (hh : h ∈ H) (t : T) : f φ (t*i h) = f φ t := by
    rw [← eqv,ball h hh]
  obtain ⟨U,x,ex,op,conj,⟨C⟩⟩ := levels (f φ) (sm φ) (rat φ) sph
  have zero (t : T) : f φ t = 0 := by
    have h : (a-1) * f φ t = 0 := by
      apply split_ball pair ap sgn conj op C orders gen ball f eqv ex _ t
      intro z
      rw [eigen,fix,sub_mul,one_mul]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr na)
  have all : f = 0 := by
    apply LinearMap.ext_on_range gen
    intro g
    funext t
    rw [eqv,zero]
    rfl
  intro y
  rw [all]
  rfl

end ClassSet
end
end ACSP
