import ACSP.PrincipalSchur
import ACSP.SeparationFromHecke

/-! # Only the ideal of the parameter is needed

The comparison for an irreducible subrepresentation may choose
unramified twists separately for each embedding. Vanishing uses
the zero set of the central character.
-/
namespace ACSP.Picard.Sim
open Filter Weil Generation LocalInertia
noncomputable section

structure ToralCenter (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  compare : ∀ {X : Type} [AddCommGroup X] [Module k X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) (sm : Smooth σ),
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ y (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ),
    DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m) →
    ∀ χ : Z →+* k, (∀ z v, center.act σ sm z v = χ z • v) →
    ∃ (μ : kˣ) (ν : I → Fin 3 → kˣ),
      RingHom.ker χ ≤ RingHom.ker (eval (toralImage (normalized μ ν A.χ)))

attribute [local instance] ToralCenter.ringZ SpectralData.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]

def SpectralData.toral (P : SpectralData t I k) : ToralCenter t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  compare := by
    intro X _ _ σ sm irr y A _ _ χ scalar
    refine ⟨P.μ,P.ν,?_⟩
    intro z zero
    obtain ⟨g,_,ne⟩ := A.witness
    have ny : y ≠ 0 := fun e => ne (congrFun ((congrArg A.f e).trans (map_zero _)) g)
    have eq := (P.principal σ sm irr _ A z y).symm.trans (scalar z y)
    exact (smul_left_injective k ny eq).trans (RingHom.mem_ker.mp zero)

variable [Nonempty I] [IsAlgClosed k] (P : ToralCenter t I k)
local notation "G" => GroupAt ℚ_[t] I

theorem ToralCenter.support (tk : (t:k) ≠ 0) {X : Type} [AddCommGroup X] [Module k X]
    {σ : G →* X ≃ₗ[k] X} (sm : Smooth σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {y : X} (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ)
    (dist : DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m)) :
    ∃ η : Torus ℚ_[t] I →* kˣ, GenericRegular η ∧
      (∃ w ∈ weilWild t, torusParameter η w ≠ 1) ∧
      ∀ z, P.eval (toralImage η) z ≠ 0 → ∃ c : k, c ≠ 0 ∧ ∀ v, P.center.act σ sm z v = c • v := by
  obtain ⟨χ,scalar⟩ := A.central_character (data t I m).compact (data t I m).iw sm irr P.center
  obtain ⟨μ,ν,le⟩ := P.compare σ sm irr _ A m dist χ scalar
  let _ : (weilWild t).Normal := weil_normal
  let _ : CompactSpace (weilWild t) := weil_compact
  have gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters A.χ) := by
    apply ramified_generic_of_distinct _ ((splitParameter ν).reciprocity m) A.lc dist
    intro i U
    obtain ⟨n,h⟩ := weil_powers U
    rw [Subgroup.index_eq_card] at h
    rw [h,Nat.cast_pow]
    exact pow_ne_zero _ tk
  exact ⟨_,normalized_regular μ ν A.χ A.lc gen,normalized_ramified μ ν A.χ gen,
    fun z nz => ⟨χ z,fun h => nz (le (RingHom.mem_ker.mpr h)),scalar z⟩⟩

end
end ACSP.Picard.Sim
