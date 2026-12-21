import ACSP.Constituent
import ACSP.PrincipalUnits
import ACSP.Unary

/-!
# Proposition 4.10 at an odd division place

Combine the local direct sum in Lemma 4.7, the definite quotient in
Lemma 4.8 and detection by restriction. The local models, the definite
arithmetic, the direct sum embedding and detection are hypotheses.
No claim about the existence of these data for arithmetic groups is
part of this file.
-/
namespace ACSP.OddDivision

open Axis Weil ClassSet Filter Topology

variable {k P S T G R Z A N : Type*} [Field k] [Field P] [TopologicalSpace P]
  [Group S] [Group T] [TopologicalSpace T] [Group G] [Group R]
  [AddCommGroup Z] [TopologicalSpace Z] [Module P Z]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CommGroup N]

/-- The sign, normalization at p and admissible levels for one unary model.
The group A is the finite adelic quaternion group, ν its reduced norm. -/
structure Definite (P : Type*) [Field P] [TopologicalSpace P]
    (ν : A →* N) (Γ : Subgroup A) (Δ : Subgroup T) (e : T →* A) (i : S →* T)
    (u : T) (Ω : S →* EvenSpace k P ≃ₗ[k] EvenSpace k P) where
  ε : A → Bool
  sgn : Sign e Γ ε
  H : Subgroup S
  θ : Bool → S ≃* S
  levels : Levels k ν e i u Γ Δ H ε θ
  pair : Marks.Pair P (twists Ω θ)
  nz : pair.c false ≠ 0
  lc : ∀ y, IsLocallyConstant (pair.val y)
  even : ∀ y x, pair.val y (-x) = pair.val y x
  φ : EvenSpace k P
  ball : ∀ h ∈ H, Ω h φ = φ
  origin : pair.val φ 0 ≠ 0
  dilate : ∀ a : P, a ≠ 0 → ∃ g : S, ∃ c : k, c ≠ 0 ∧
    ∀ x, pair.val (twists Ω θ false g φ) x = c * pair.val φ (a*x)

/-- Only the order and the local topology at r are needed to give u
an odd period on smooth vectors. -/
def Principal (u : T) : Prop :=
  ∃ (O D : Type) (_ : Ring O) (_ : Group D)
    (value : D →* O) (j : D →* T) (I : Ideal O) (p : ℕ) (d : D),
    u = j d ∧ value d - 1 ∈ I ∧ (p : O) ∈ I ∧ Odd p ∧
    ∀ U : Set T, IsOpen U → 1 ∈ U → ∃ n : ℕ, ∀ v, value v - 1 ∈ I^(n+1) → j v ∈ U

theorem Principal.period {u : T} (principal : Principal u) {X : Type*}
    [AddCommGroup X] [Module k X] (τ : T →* X ≃ₗ[k] X)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x)) (x : X) :
    ∃ m : ℕ, Odd m ∧ τ (u^m) x = x := by
  obtain ⟨O,D,_,_,value,j,I,p,d,rfl,hd,hp,odd,basis⟩ := principal
  simpa using period_of_order value j d hd hp odd basis (smooth x)

variable [CharP k 2] [NeBot (𝓝[≠] (0 : P))] [NeBot (𝓝[≠] (0 : P × Z))]
    [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [ContinuousNeg P] [Nontrivial Z] [LocallyCompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] [ContinuousNeg Z]
    [Group.IsPerfect S] [IsSimpleGroup (S ⧸ Subgroup.center S)]
    [Group.IsPerfect R] [IsSimpleGroup (R ⧸ Subgroup.center R)]

/-- The exclusion for the quaternionic plane, in characteristic two.
S is the one-plane subgroup of the split group G at p. The element r₀
in the local group R at the division place acts as the unit u in T. -/
theorem no_classes {X H Y C I : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup H] [Module k H]
    [AddCommGroup Y] [Module k Y]
    (ρ : G →* X ≃ₗ[k] X) (σ : R →* X ≃ₗ[k] X) (τ : T →* X ≃ₗ[k] X)
    (res : X →ₗ[k] H) (Δ : Subgroup T) (i : S →* T) (a : S →* G)
    (u : T) (principal : Principal u)
    (r₀ : R) (nc : r₀ ∉ Subgroup.center R) (agree : σ r₀ = τ u)
    (smooth : ∀ x, IsLocallyConstant (fun t => τ t x))
    (rational : ∀ δ ∈ Δ, ∀ x, res (τ δ x) = res x)
    (comm : ∀ g, Commute (ρ g) (τ u))
    (apart : ∀ g, u*i g = i g*u) (first : ∀ g, ρ (a g) = τ (i g))
    (detect : Detect τ i u res)
    (noFixed : ∀ x, (∀ r, σ r x = x) → x = 0)
    (ω : C → G →* Y ≃ₗ[k] Y) (M : ∀ c, Model P (P × Z) (ω c))
    (coords : Coordinates I ρ ω)
    (Ω : C → S →* EvenSpace k P ≃ₗ[k] EvenSpace k P)
    (slice : ∀ c, Slice a (Ω c) (M c).coreAction)
    (ν : A →* N) (Γ : Subgroup A) (e : T →* A)
    (ap : Approximation e i Δ Γ)
    (data : ∀ c, Definite P ν Γ Δ e i u (Ω c)) :
    ∀ x : X, x = 0 := by
  have models := from_local_constituents ρ τ i a first Ω
    (fun c => (M c).coreAction) slice (coords.copies M)
  apply exclude ρ σ τ res Δ i u Ω r₀ nc agree smooth rational (principal.period τ smooth)
    comm detect models _ noFixed
  intro c
  let d := data c
  exact ClassSet.unary d.pair ap d.sgn d.levels apart d.ball d.nz d.lc d.even d.origin d.dilate

end ACSP.OddDivision
