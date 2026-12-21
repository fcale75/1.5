import ACSP.SimultaneousCentralTwist
import ACSP.SplitFactorAttachment

/-! # Conductor comparison for central twists at a split place -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [NormedField K] (r : Split Z.norms K)

def SplitConductorGalois : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ _ : Realization (Δ) σ e,
    Smooth σ → Admissible σ → (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    (∃ x : X, x ≠ 0 ∧ ∀ g, integralGL (PadicInt.subring t) g → σ (s.factor.incl g) x = x) →
    ∀ {Y : Type} [AddCommGroup Y] [Module K₂ Y] [Nontrivial Y] (τ : GL (Fin 2) K →* Y ≃ₗ[K₂] Y),
      Smooth τ → Admissible τ → (∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧ (Rec).inertia s.v ≤ ρ.ker ∧
        (∀ v, v ≠ s.v → v ≠ r.v → AwayFromTwo v → SphericalComparison (N) σ ρ v) ∧
        ∀ ω : Kˣ →* K₂ˣ, IsLocallyConstant ω →
          (∀ c y, τ (GeneralLinearGroup.scalar (Fin 2) c) y = (ω c).val • y) →
          ∀ n : ℕ, ∃ a, ArtinAt r.v (CentralTwist.twist ρ n) a ∧ centralConductor τ ω n a

variable [IsUltrametricDist K] [ProperSpace K]

theorem SplitConductorGalois.factors {O : Subring K} {m : ℕ}
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (small : ‖(below r.v : K)‖ < 1)
    (bound : ∀ z ∈ O, ‖z‖ ≤ 1) (nz : (m:K) ≠ 0) (lt : ‖(m:K)‖ < 1)
    (h : SplitConductorGalois J e s r) : SplitFactorGalois J e s r O m := by
  intro X add mod σ inf M sm ad irr sph Y addY modY nt τ sn adm ir tensor
  obtain ⟨ρ,ct,unr,good,compat⟩ := h σ inf M sm ad irr sph τ sn adm ir tensor
  refine ⟨ρ,ct,unr,good,?_⟩
  intro sc
  let i := r.chart.toHomeomorph
  have : TotallyDisconnectedSpace (GL (Fin 2) K) := ⟨isTotallyDisconnected_of_image
    i.continuous.continuousOn i.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (L.G r.v) := L.locally_compact r.v
  have : LocallyCompactSpace (GL (Fin 2) K) := i.isClosedEmbedding.locallyCompactSpace
  obtain ⟨ω,lc,central⟩ := gl_central_character τ sn adm ir
  have po := below_prime r.v
  have oo := po.odd_of_ne_two (by
    intro h
    have hm := below_mem r.v
    rw [h,Nat.cast_ofNat] at hm
    exact odd hm)
  exact CentralTwist.conductor_principal ρ ω po oo (below_mem r.v) small lc ct sc τ central
    (compat ω lc central) bound nz lt

end
end ACSP.LocalGroups
