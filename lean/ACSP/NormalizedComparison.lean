import ACSP.ModulusThree
import ACSP.SmoothInduction
import ACSP.RegularVanishing

/-! # The local comparison in normalized induction

The input is stated for a nonzero smooth admissible irreducible
representation and the actual space of functions in normalized
induction. The parameter need only be identified up to conjugacy.
-/
namespace ACSP.Picard.Sim
open LocalInertia ClassSet Weil
noncomputable section
variable {I k : Type} [Fintype I] [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t

def normalizedInduction (q : kˣ) (η : (T) →* kˣ) :=
  Principal.series (upper ℚ_[t] I) diag (halfModulus t I q * η)

def isConjugate (φ ψ : (W) →* GroupAt k I) : Prop :=
  ∃ g : GroupAt k I, ∀ w, φ w = g * ψ w * g⁻¹

structure LocalComparison (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  invariant : ∀ φ ψ, isConjugate φ ψ → eval φ = eval ψ
  attach : ∀ {X : Type} [AddCommGroup X] [Module k X] [Nontrivial X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ), Admissible σ →
    (∀ Y, Stable σ Y → Y ≠ ⊥ → Y = ⊤) →
    ∃ φ : weil t →* GroupAt k I, (∀ z v, center.act σ sm z v = eval φ z • v) ∧
    ∀ (q : kˣ), q.val = (t : k) → ∀ η : Torus ℚ_[t] I →* kˣ, IsLocallyConstant η →
      Principal.Embeds (upper ℚ_[t] I) diag (halfModulus t I q * η) σ →
      isConjugate φ (toralImage η)

attribute [local instance] LocalComparison.ringZ

theorem normalize_embedding {X : Type} [AddCommGroup X] [Module k X]
    {σ : (G) →* X ≃ₗ[k] X} (sm : Smooth σ) {x : X}
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) x) (q : kˣ) :
    Principal.Embeds (upper ℚ_[t] I) diag
      (halfModulus t I q * normalized 1 (inverseHalf q) A.χ) σ := by
  rw [normalize_cancel]
  exact Principal.embeds sm A

variable (P : LocalComparison t I k)

theorem LocalComparison.principal (q : kˣ) (hq : q.val = (t : k)) :
    P.center.PrincipalSeries (upper ℚ_[t] I) diag (K t I)
      (fun ξ => P.eval (toralImage (normalized 1 (inverseHalf q) ξ))) := by
  intro X _ _ σ sm irr x A
  have ad := (Principal.embeds sm A).admissible (data t I 0).compact (data t I 0).iw
  have : Nontrivial X := by
    obtain ⟨g,_,ne⟩ := A.witness
    exact ⟨x,0,fun h => ne (congrFun ((congrArg A.f h).trans (map_zero _)) g)⟩
  obtain ⟨φ,c,ind⟩ := P.attach σ sm ad irr
  have eq := P.invariant _ _ (ind q hq _ (normalized_smooth _ _ A.lc)
    (normalize_embedding sm A q))
  intro z v
  rw [c,eq]

def LocalComparison.spectral (ne : (t : k) ≠ 0) : SpectralData t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  μ := 1
  ν := inverseHalf (Units.mk0 _ ne)
  principal := P.principal _ rfl

end
end ACSP.Picard.Sim
