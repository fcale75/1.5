import ACSP.TateReduction
import ACSP.TateAdjoint
import ACSP.HalfTheta
import ACSP.IsogenyTheta

/-! # The geometric hypotheses for the two-level determinant argument

Use the actual theta group, its commutator pairing, inversion, and
the action of the arithmetic subgroup. No section of the theta group,
torus action over the residue field, basis or permutation is supplied.
-/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp RankOne Levels Inversion ThetaExtension.Symmetry Multiplicative
open scoped commutatorElement
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    {b c : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} {T : Isogeny b} {i : I}
    {S A : Type} [Group S] [Group A] [TopologicalSpace A]
    {ι : Group₂ ℚ_[p] →* A} {P Q : OpenSubgroup A} {δ : S →* A}
    {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]

local notation "M" => Vec I (ZMod p)

structure Geometry (δ : S →* A) (χ : lattice δ P →* kˣ) (Q : OpenSubgroup A)
    (b : M →ₗ[ZMod p] M) (V G : Type) [AddCommGroup V] [Module k V] [Group G] where
  E : ThetaExtension k G (Multiplicative M)
  inv : E.Symmetry
  θ : G →* V ≃ₗ[k] V
  scalar : ∀ a v, θ (E.scalar a) v = a.val • v
  pairing : ∀ x y z, ⁅x,y⁆ = ⁅x,z⁆ →
    form (E.q x).toAdd (E.q y).toAdd = form (E.q x).toAdd (E.q z).toAdd
  ω : V
  nz : ω ≠ 0
  descent : ∀ x ∈ b.ker, ∃ t, E.q t = ofAdd x ∧ θ t ω = ω
  inversion : V ≃ₗ[k] V
  line : ∃ a : kˣ, inversion ω = a.val • ω
  natural : ∀ t v, inversion (θ t v) = θ (inv.s t) (inversion v)
  dimension : Module.finrank k V = p ^ Fintype.card I
  γ : Q.toSubgroup →* M ≃ₗ[ZMod p] M
  lc : ∀ m, IsLocallyConstant (fun q => γ q m)
  ρ : lattice δ Q →* V ≃ₗ[k] V
  g : lattice δ Q → G →* G
  over : ∀ x t, E.q (g x t) = ofAdd (γ (atLevel δ Q.toSubgroup x) (E.q t).toAdd)
  symm : ∀ x t, g x (inv.s t) = inv.s (g x t)
  conjugate : ∀ x t v, ρ x (θ t v) = θ (g x t) (ρ x v)
  pull : ∀ (x : lattice δ Q) (hx : x.val ∈ lattice δ P),
    ρ x ω = (χ ⟨x.val,hx⟩).val • ω

variable {χ : lattice δ P →* kˣ} (D : Geometry δ χ Q b V G)

theorem Geometry.stable (t : G) (fix : D.θ t D.ω = D.ω) :
    D.θ (D.inv.s t) D.ω = D.ω := by
  obtain ⟨a,ha⟩ := D.line
  have e := D.natural t D.ω
  rw [fix,ha,map_smul] at e
  exact (smul_right_injective _ a.ne_zero) e.symm

theorem Geometry.action (ne : (2 : ZMod p) ≠ 0) (d : Dual T c)
    (he : Sp.basis (ZMod p) (.inl i) ∈ b.range)
    (std : Level ι i ⊤ P) (image : Level ι i T.B.range Q)
    (compat : T.Conjugates D.γ ι i) :
    Nonempty (IsogenyAction δ χ (T.commonTorus ⟨he,d.isotropic⟩ std image) b i V) := by
  obtain ⟨α,tor,inter⟩ := T.descend D.γ ⟨he,d.isotropic⟩ std image compat
  obtain ⟨a,law,mul⟩ := D.inv.section_law D.θ ne D.scalar
  refine ⟨⟨fun x => D.θ (sectionAt p D.inv x),a,law,D.ω,D.nz,
    D.inv.section_fixed D.θ b.ker D.ω D.descent D.stable,d.separates ?_,
    D.dimension.trans d.size.symm,D.ρ,fun q m => D.γ q m,D.lc,α,tor,inter,?_,D.pull⟩⟩
  · intro x y z eq
    have e : a x y / a y x = a x z / a z x := Units.ext (by simpa [div_eq_mul_inv] using eq)
    have u := D.pairing (sectionAt p D.inv x) (sectionAt p D.inv y) (sectionAt p D.inv z)
      (by rw [D.inv.section_comm mul,D.inv.section_comm mul,e])
    simpa only [D.inv.section_q ne,toAdd_ofAdd] using u
  · intro x m v
    rw [D.conjugate,D.inv.section_map (D.g x) _ (D.over x) (D.symm x)]

variable {R Y Z Γ H : Type} [Group R] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] {E : Evaluation k Y Z}
    {F : Action E R} {s u : F.Δ} [Group Γ] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    {f : Γ →* H} {U : OpenSubgroup H}

theorem theta_test (π : Plane F s u) (j : lattice f U →* F.Δ)
    (L : Subgroup Γ) {Q' : OpenSubgroup (adelic f L)}
    {r : Group₂ ℚ_[p] →* adelic f L} (large : 3 < p)
    (d : Dual T c) (he : Sp.basis (ZMod p) (.inl i) ∈ b.range)
    (std : Level r i ⊤ (sublevel f L U)) (image : Level r i T.B.range Q')
    (data : Geometry (Arithmetic.diagonal f L)
      (π.lineCharacter.comp (Plane.onSubgroup j L)) Q' b V G)
    (compat : T.Conjugates data.γ r i) : π.ThetaTest j L := by
  have ne : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := fun e =>
      (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p 2).mp e))
    simpa using h
  obtain ⟨act⟩ := data.action ne d he std image compat
  exact π.theta_of_isogeny j L large ⟨he,d.isotropic⟩ act

end
end ACSP.Arithmetic.Dihedral.Tate
