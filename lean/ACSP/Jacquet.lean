import ACSP.UnipotentTest
import ACSP.ContractAverages

/-!
# Nonvanishing of the ordinary Jacquet module in the regular case

For a nonzero eigenvector x, choose a functional with the same
character and nonzero value at x by compact averaging. Its coefficient
on the upper unipotent group is supported on the intersection with
the principal subgroup, where it is constant. This proves survival
without the convolution identity for a contracting torus element.
-/
namespace ACSP.Picard
open Frequency Matrix
open scoped Matrix

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    {P U : Subgroup G} {θ : P →* kˣ} {ρ : G →* V ≃ₗ[k] V}

def Matches (θ : P →* kˣ) (g : G) : Prop :=
  ∀ a b : P, g * a.val = b.val * g → θ a = θ b

theorem coefficient {x : V} (eig : Eigen (ρ.comp P.subtype) θ x)
    {l : V →ₗ[k] k} (law : ∀ a : P, ∀ y, l (ρ a.val y) = (θ a : k) * l y)
    {g : G} (ne : l (ρ g x) ≠ 0) : Matches θ g := by
  intro a b eq
  have act : ρ a.val x = (θ a : k) • x := eig a
  have e : ρ g (ρ a.val x) = ρ b.val (ρ g x) := by
    rw [← LinearEquiv.mul_apply,← map_mul,eq,map_mul,LinearEquiv.mul_apply]
  have h := congrArg l e
  rw [act,map_smul,map_smul,smul_eq_mul,law] at h
  exact Units.ext (mul_right_cancel₀ ne h)

theorem survives (avg : LocalAverages (ρ.comp P.subtype) θ)
    (unip : LocalAverages (ρ.comp U.subtype) 1)
    (test : ∀ g ∈ U, Matches θ g → g ∈ P)
    (trivial : ∀ a : P, a.val ∈ U → θ a = 1)
    (x : V) (nx : x ≠ 0) (eig : Eigen (ρ.comp P.subtype) θ x) :
    Occurs (ρ.comp U.subtype) 1 x := by
  obtain ⟨l,nz,law⟩ := (functional _ _ _).mp (occurs_of_eigen _ _ avg x nx eig)
  have eq (g : U) : twist (ρ.comp U.subtype) 1 g x = ρ g.val x := by simp [twist]
  apply indicator_detects _ _ unip x (P.comap U.subtype) l nz
  · intro g hg
    rw [eq]
    exact (law ⟨g.val,hg⟩ x).trans (by rw [trivial _ g.property,Units.val_one,one_mul])
  · intro g hg
    rw [eq]
    by_contra ne
    exact hg (test g.val g.property (coefficient eig law ne))

variable {F I J B : Type*} [Field F] [Fintype J] [DecidableEq J] [Group B]
    {O : Subring F} {ψ : F → kˣ} {b : F} {a : I → J → F}

/-- The principal-level character in diagonal coordinates. A test
in a single factor has the prescribed value. The other matrix factors
and the scalar multiplier stay at one. -/
structure DiagonalType (P U : Subgroup G) (θ : P →* kˣ)
    (O : Subring F) (ψ : F → kˣ) (b : F) (a : I → J → F) (B : Type*) [Group B] where
  matrix : I → G →* Matrix J J F
  scalar : G →* B
  separate : ∀ g h, scalar g = scalar h → (∀ i, matrix i g = matrix i h) → g = h
  regular : ∀ i r s, r ≠ s → (a i r - a i s)⁻¹ ∈ O ∧ a i r ≠ a i s
  element : ∀ i (X : Matrix J J F), (∀ r s, X r s ∈ O) → ∃ z : P, scalar z.val = 1 ∧
    matrix i z.val = 1 + b • X ∧ (∀ j, j ≠ i → matrix j z.val = 1) ∧
    θ z = ψ (b⁻¹ * trace (diagonal (a i) * X))
  diag : ∀ g ∈ U, ∀ i r, matrix i g r r = 1
  level : ∀ g ∈ U, (∀ i r s, b⁻¹ * (matrix i g - 1) r s ∈ O) → g ∈ P
  trivial : ∀ z : P, z.val ∈ U → θ z = 1

namespace DiagonalType
variable (D : DiagonalType P U θ O ψ b a B)

theorem intertwines {g : G} (matchθ : Matches θ g) (i : I) :
    Intertwines O ψ b (a i) (D.matrix i g) := by
  intro X Y hx hy eq
  obtain ⟨x,sx,vx,ox,tx⟩ := D.element i X hx
  obtain ⟨y,sy,vy,oy,ty⟩ := D.element i Y hy
  rw [← tx,← ty]
  apply matchθ
  apply D.separate
  · rw [map_mul,map_mul,sx,sy,mul_one,one_mul]
  intro j
  rw [map_mul,map_mul]
  by_cases e : j = i
  · subst j
    rw [vx,vy,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,
      Matrix.smul_mul,eq]
  rw [ox j e,oy j e,mul_one,one_mul]

include D in
theorem test [Nonempty J] (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (deep : b⁻¹ ∉ O) (g : G) (hg : g ∈ U) (m : Matches θ g) : g ∈ P :=
  D.level _ hg (fun i => principal val add conductor (D.regular i) deep
    (D.diag g hg i) (D.intertwines m i))

end DiagonalType

variable {G₀ : Type} [Group G₀] [TopologicalSpace G₀] {P₀ U₀ : Subgroup G₀}
    [IsTopologicalGroup P₀] [CompactSpace P₀] [TotallyDisconnectedSpace P₀] {θ₀ : P₀ →* kˣ}

theorem jacquet [Nonempty J] (D : DiagonalType P₀ U₀ θ₀ O ψ b a B)
    (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O) (deep : b⁻¹ ∉ O)
    (orders : ∀ N : OpenNormalSubgroup P₀,
      (Nat.card (P₀ ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (contract : ∀ S : Set U₀, S.Finite → ∃ g : G₀, ∀ u ∈ S, g * u.val * g⁻¹ ∈ P₀)
    (lc : IsLocallyConstant θ₀) (μ : G₀ →* V ≃ₗ[k] V)
    (sm : ∀ x, IsLocallyConstant (fun g => μ g x))
    (x : V) (nx : x ≠ 0) (eig : Eigen (μ.comp P₀.subtype) θ₀ x) :
    Occurs (μ.comp U₀.subtype) 1 x :=
  survives (compact_averages _ _ orders (fun y => (sm y).comp_continuous continuous_subtype_val) lc)
    (unipotent_averages μ P₀ U₀ orders sm contract) (D.test val add conductor deep)
    D.trivial x nx eig

end ACSP.Picard
