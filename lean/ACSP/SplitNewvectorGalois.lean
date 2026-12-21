import ACSP.SplitTwistFactor
import ACSP.TwistFrobenius

/-! # Conductor comparison for each representation separately

The comparison need only supply one Galois representation with the right
conductor for each automorphic representation. Its choice for a twisted
form is independent of the original choice.
-/
namespace ACSP.ClassSet
open Matrix
noncomputable section
variable {P k Y : Type} [NormedField P] [Field k] [AddCommGroup Y] [Module k Y]
    (τ : GL (Fin 2) P →* Y ≃ₗ[k] Y)

def newvectorConductor (a : ℕ) : Prop :=
  ∃ π : P, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ z : P, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖) ∧
    IsLeast {b | ∃ y : Y, y ≠ 0 ∧ ∀ g, newLevel ‖π‖ b g → τ g y = y} a

theorem newvectorConductor.twist (χ : GL (Fin 2) P →* kˣ)
    (ω : Pˣ →* kˣ) (n : ℕ) {a : ℕ}
    (eq : ∀ g, χ g = ω (GeneralLinearGroup.det g) ^ n)
    (h : newvectorConductor (twistBy τ χ) a) : centralConductor τ ω n a := by
  simpa only [newvectorConductor,twistBy_apply,eq,centralConductor,hasNewLevel] using h

end
end ACSP.ClassSet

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

local notation "nrZ" => J.points.scalar.comp Z.norms.ν

def SplitNewvectorGalois : Prop :=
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
        ∃ a, ArtinAt r.v ρ a ∧ newvectorConductor τ a

open FiniteIdeles.CentralTwist
variable {X Y : Type} [AddCommGroup X] [Module (PadicAlgCl 2) X]
    [AddCommGroup Y] [Module (PadicAlgCl 2) Y] [Nontrivial Y]
    (σ : L.H →* X ≃ₗ[PadicAlgCl 2] X)
    (τ : GL (Fin 2) K →* Y ≃ₗ[PadicAlgCl 2] Y)

set_option maxHeartbeats 900000 in
theorem SplitNewvectorGalois.tame_conductor
    (inf : ¬ FiniteDimensional K₂ X) (M : Realization (Δ) σ e)
    (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (sph : ∃ x : X, x ≠ 0 ∧ ∀ g, integralGL (PadicInt.subring t) g → σ (s.factor.incl g) x = x)
    (sn : Smooth τ) (adm : Admissible τ) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (factor : IsTensorFactor r.factor σ τ)
    (ω : Kˣ →* K₂ˣ) (act : ∀ u y, τ (GeneralLinearGroup.scalar (Fin 2) u) y = (ω u).val • y)
    (ρ : Galois F →* GL (Fin 2) K₂) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (good : ∀ v, v ≠ s.v → v ≠ r.v → AwayFromTwo v → SphericalComparison (N) σ ρ v)
    (n : ℕ) (tame : (Rec).wild r.v ≤ (FiniteIdeles.CentralTwist.twist ρ n).ker)
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (h : SplitNewvectorGalois J e s r) :
    ∃ a, centralConductor τ ω n a ∧ a ≤ 2 := by
  have : Nontrivial X := by obtain ⟨x,hx,_⟩ := sph; exact ⟨x,0,hx⟩
  have : LocallyCompactSpace L.H := by
    let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
      Eventually.of_forall (fun _ => rfl)⟩
    exact box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
      (box.level.isOpen.mem_nhds box.level.one_mem)
  obtain ⟨χ,lc,central⟩ := smooth_central_character σ (nrZ) J.points.norm_central
    (J.points.scalar_continuous.comp (N).continuous) sm ad irr
  have lc' : IsLocallyConstant ⇑(χ^n) := lc.comp (fun c => c^n)
  let ψ := (χ^n).comp r.factor.incl
  have ls : IsLocallyConstant ψ := lc'.comp_continuous r.inc
  let M' := Realization.centralTwist σ (nrZ) χ M J.points.norm_central central
    J.points.norm_rational lc sm n
  have sph' := Split.twist_spherical J s σ χ central (PadicInt.subring t) n sph
  have fac := IsTensorFactor.twisted r.factor σ τ (χ^n) lc' factor
  obtain ⟨η,cs,_,sphGood,a,art,newform⟩ := h (twistBy σ (χ^n)) inf M'
    (twistBy_smooth _ _ lc' sm) (twistBy_admissible _ _ lc' ad) (twistBy_simple _ _ irr) sph'
    (twistBy τ ψ) (twistBy_smooth _ _ ls sn) (twistBy_admissible _ _ ls adm)
    (twistBy_simple _ _ ir) fac
  have tr := central_twist_frobenius J χ central sm ad irr lc good n η sphGood
  have po := below_prime r.v
  have oo := po.odd_of_ne_two (by
    intro h
    have hm := below_mem r.v
    rw [h,Nat.cast_ofNat] at hm
    exact odd hm)
  have tame' := tame_of_traces po oo (below_mem r.v) (twist_continuous ρ ct n) cs tr tame
  refine ⟨a,newvectorConductor.twist τ ψ ω n ?_ newform,art.tame tame'⟩
  intro g
  rw [MonoidHom.comp_apply,MonoidHom.pow_apply,Split.twist_restrict J r σ χ central τ factor ω act]

end
end ACSP.LocalGroups
