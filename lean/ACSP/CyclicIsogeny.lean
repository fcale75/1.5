import ACSP.CyclicExtension
import ACSP.CyclicPairing
import ACSP.TateGeometry

/-! # A single cyclic isogeny suffices

Use the quotient dual to the chosen order p subgroup. Locally its
image lattice has index p. The cohomology dimension is p and the
theta quotient is the two-dimensional discriminant group. The action
on that group need only be specified on rational elements.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open Sp RankOne Tate Levels Inversion Multiplicative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
    {S A X : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace X] [Zero X] {P : OpenSubgroup A} {δ : S →* A}
    {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    (B : Block p A X)

local notation "M" => Vec Unit (ZMod p)
local notation "Q" => B.level (newDiag p)

structure DegreePrime (δ : S →* A) (χ : lattice δ P →* kˣ)
    (V G : Type) [AddCommGroup V] [Module k V] [Group G] where
  E : ThetaExtension k G (Multiplicative M)
  inv : E.Symmetry
  θ : G →* V ≃ₗ[k] V
  scalar : ∀ a v, θ (E.scalar a) v = a.val • v
  nondegenerate : ∀ x, (∀ t, Commute x t) → E.q x = 1
  ω : V
  nz : ω ≠ 0
  descent : ∀ x ∈ (first p).ker, ∃ t, E.q t = ofAdd x ∧ θ t ω = ω
  inversion : V ≃ₗ[k] V
  line : ∃ a : kˣ, inversion ω = a.val • ω
  natural : ∀ t v, inversion (θ t v) = θ (inv.s t) (inversion v)
  dimension : Module.finrank k V = p
  γ : lattice δ (Q) →* M ≃ₗ[ZMod p] M
  classes : ∀ a x y, red y = γ a (red x) →
    (B.τ (δ a.val) (representative x,0)).1 - representative y ∈ vectors (newDiag p)
  ρ : lattice δ (Q) →* V ≃ₗ[k] V
  g : lattice δ (Q) → G →* G
  over : ∀ x t, E.q (g x t) = ofAdd (γ x (E.q t).toAdd)
  symm : ∀ x t, g x (inv.s t) = inv.s (g x t)
  conjugate : ∀ x t v, ρ x (θ t v) = θ (g x t) (ρ x v)
  pull : ∀ (x : lattice δ (Q)) (hx : x.val ∈ lattice δ P),
    ρ x ω = (χ ⟨x.val,hx⟩).val • ω

variable {χ : lattice δ P →* kˣ}

theorem geometric_input (d : DenseRange δ) (D : DegreePrime B δ χ V G) :
    ∃ data : Geometry δ χ (Q) (first p) V G, B.OnClasses data.γ := by
  obtain ⟨γ,act,lc,eq⟩ := B.extend d D.γ D.classes
  refine ⟨⟨D.E,D.inv,D.θ,D.scalar,detect D.nondegenerate,D.ω,D.nz,D.descent,D.inversion,
    D.line,D.natural,?_,γ,lc,D.ρ,D.g,?_,D.symm,D.conjugate,D.pull⟩,act⟩
  · simpa using D.dimension
  · intro x t
    rw [eq,D.over]

variable {R Y Z Γ H : Type} [Group R] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] {E : Evaluation k Y Z}
    {F : Action E R} {s u : F.Δ} [Group Γ] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    {f : Γ →* H} {U : OpenSubgroup H}

theorem cyclic_test (π : Plane F s u) (j : lattice f U →* F.Δ)
    (L : Subgroup Γ) (block : Block p (adelic f L) X)
    (large : 3 < p) (level : block.level (stdDiag p) ≤ sublevel f L U)
    (D : DegreePrime block (Arithmetic.diagonal f L)
      (π.lineCharacter.comp (Plane.onSubgroup j L)) V G) : π.ThetaTest j L := by
  obtain ⟨data,act⟩ := geometric_input block (diagonal_dense f L) D
  exact theta_test π j L large (dual_pair p) (first_mem p)
    (fun g hg kg => level (block.standard g hg kg)) block.changed data (block.conjugates act)

end
end ACSP.Arithmetic.Dihedral.Cyclic
