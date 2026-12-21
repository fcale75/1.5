import ACSP.DoubleCosetCohomology

/-! # Splitting a product coset into the away and local labels -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

open Singular
namespace DoubleCosets
variable {Γ R D : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}
variable (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R) [Finite I]
local notation "K" => LocalLevel.principal t I
variable [MulAction Γ (R ⧸ U)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U) =
    QuotientGroup.mk (δ γ * r))

def separate (q : ℕ) (z : Label δ τ U (K q)) : Labels τ (R ⧸ U) q :=
  let p := QuotientGroup.prodEquiv U (fullLevel t I q) z.val
  ⟨p.1,p.2⟩

def joinLabel (q : ℕ) (z : Labels τ (R ⧸ U) q) : Label δ τ U (K q) :=
  ⟨(QuotientGroup.prodEquiv U (fullLevel t I q)).symm (z.away,z.localCoset)⟩

def splitMap (q : ℕ) : C(Space δ τ U D (K q),Base τ (R ⧸ U) D q) :=
  descend (separate δ τ U q) (by
    intro γ z
    obtain ⟨r,g,rfl⟩ := label_rep z
    change Labels.atPoint τ q (QuotientGroup.mk (δ γ*r) : R ⧸ U) (τ γ*g) =
      Labels.atPoint τ q (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)
    rw [act])

def joinMap (q : ℕ) : C(Base τ (R ⧸ U) D q,Space δ τ U D (K q)) :=
  descend (joinLabel δ τ U q) (by
    intro γ z
    obtain ⟨x,g,rfl⟩ := Labels.every z
    obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
    change joinLabel δ τ U q (Labels.atPoint τ q (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)) =
      label δ τ U (K q) (δ γ*r) (τ γ*g)
    rw [act]
    rfl)

theorem split_point (q : ℕ) (r : R) (g : G) (d : D) :
    splitMap δ τ U act q (point r g d) =
      Quotient.mk (MulAction.orbitRel Γ _) (Labels.atPoint τ q (QuotientGroup.mk r : R ⧸ U) g,d) := rfl

theorem section_map (q : ℕ) :
    (splitMap (D := D) δ τ U act q).comp (joinMap δ τ U act q) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y,g,d,rfl⟩ := Admits.every_base x
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective y
  rfl

theorem retract_map (q : ℕ) :
    (joinMap (D := D) δ τ U act q).comp (splitMap δ τ U act q) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨r,g,d,rfl⟩ := point_rep x
  rfl

theorem natural {n q : ℕ} (h : Admits n q a) :
    (splitMap (D := D) δ τ U act q).comp
      (project (V := K n) (W := K q) (a := a) h) =
      h.proj.comp (splitMap δ τ U act n) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨r,g,d,rfl⟩ := point_rep x
  rfl

end DoubleCosets

end
end ACSP.Picard.Sim.Ball
