import ACSP.CuspidalLifts
import ACSP.LiftedTwist
import ACSP.PlaceTensorExistence
import ACSP.GaloisOnFactors
import ACSP.ParityComparison
import ACSP.WildCancellation

/-! # Galois comparison for a single irreducible representation at two split places

At the first place the representation is spherical. At the second
we only require a twisted fixed vector when wild inertia acts by scalars.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    {U : OpenSubgroup L.H}
    {f : Classes J.points.diagonal.range U.toSubgroup → PadicAlgCl 2}
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
local notation "C₀" => regular L.H K₂
local notation "b₀" => pullClass (Δ) U.toSubgroup K₂ f
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable (D : ClassData J.points.diagonal.range) (e : PadicAlgCl 2 ≃+* ℂ)
    (Q : SimpleQuotient (regular L.H (PadicAlgCl 2))
      (pullClass J.points.diagonal.range U.toSubgroup (PadicAlgCl 2) f))
local notation "V₀" => (cyclic (C₀) (b₀) ⧸ Q.N)
local notation "liftQ" => componentMap D e U.isOpen Q

open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [Field K] [TopologicalSpace K] (r : Split Z.norms K) (O : Subring K) (m : ℕ)
local notation "T₀" => twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K₂

def SplitFactorGalois : Prop :=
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
        (WildReciprocity.Scalar (Rec) r.v ρ → ∃ y : Y, y ≠ 0 ∧ ∃ χ : Kˣ →* K₂ˣ,
          ∀ g ∈ principalGL O m, (χ (GeneralLinearGroup.det g)).val • τ g y = y)

set_option maxHeartbeats 1200000 in
theorem SplitFactorGalois.component
    (inf : ¬ FiniteDimensional K₂ (V₀)) (cp : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U)
    (a : (N).primes U s.v r.v → K₂)
    (eig : ∀ q, hecke K₂ (Δ) U.toSubgroup (Norms.operator cp q).S f = a q • f)
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (forms : SplitFactorGalois J e s r O m) :
    ∃ ρ : Galois F →* GL (Fin 2) K₂,
      (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧ (Rec).inertia s.v ≤ ρ.ker ∧
      (∀ q : (N).primes U s.v r.v, hecke K₂ (Δ) U.toSubgroup (Norms.operator cp q).S f =
        (ρ ((Rec).frob q.val)).val.trace • f) ∧
      (Wild.ScalarTrace (fun g : (Rec).wild r.v => (ρ g.val).val.trace) → ∀ y, liftQ y ∈ T₀) := by
  let M := occurrence Q U.isOpen
  have sm := M.smooth_target
  have ad := M.admissible D.fin
  obtain ⟨W,nt,τ,sn,adm,ir,cover,tensor⟩ :=
    r.toPlace.exists_factor Q.σ sm ad Q.irreducible (x := imageVector Q) Q.nz
  obtain ⟨ρ,ct,unr,good,depth⟩ := forms Q.σ inf (M.realization D e) sm ad Q.irreducible
    ⟨imageVector Q,Q.nz,fun g hg => image_fixed Q _ (full g hg)⟩ τ sn adm ir tensor
  refine ⟨ρ,ct,unr,?_,?_⟩
  · intro q
    have fix : imageVector Q ∈ fixedSpace Q.σ U.toSubgroup := image_fixed Q
    have sp : ∃ x, x ≠ 0 ∧ ∀ g ∈ L.K q.val, Q.σ ((L.factor q.val).incl g) x = x :=
      ⟨_,Q.nz,fun g hg => fix _ (q.property.full.incl g hg)⟩
    have hp := (SphericalComparison.polynomial sm ad Q.irreducible q.property.first
      q.property.odd q.property.split sp (good q.val q.property.first q.property.second q.property.odd)).2
    obtain ⟨T,h⟩ := (satake_iff («N» := Z.norms) sm ad Q.irreducible q.property.first
      q.property.odd q.property.split sp ρ).mpr hp
    have both := Norms.trace_at_good cp q T Q.irreducible fix
    dsimp only at both
    rw [← (roots_two h).1] at both
    have eq := smul_left_injective K₂ (show imageVector Q ≠ 0 from Q.nz)
      ((image_hecke Q (Norms.operator cp q).representatives (eig q)).symm.trans both)
    rw [eig,eq]
  intro tr
  have po := below_prime r.v
  have oo : Odd (below r.v) := po.odd_of_ne_two (by
    intro h
    have hm := below_mem r.v
    rw [h,Nat.cast_ofNat] at hm
    exact odd hm)
  have : CompactSpace ((Rec).wild r.v) :=
    isCompact_iff_compactSpace.mp ((Rec).closed r.v).isCompact
  have lc := (Rec).smooth_at_odd po oo (below_mem r.v) ρ ct
  have sc : WildReciprocity.Scalar (Rec) r.v ρ := Wild.scalar_of_trace
    (ρ.comp ((Rec).wild r.v).subtype) lc.range_finite.to_subtype tr
  exact lift_twisted r.factor Q.σ τ GeneralLinearGroup.det (principalGL O m)
    (componentMap D e U.isOpen Q) (component_injective D e U.isOpen Q)
    (component_action D e U.isOpen Q) (component_smooth D e U.isOpen Q) ir cover (depth sc)

end
end ACSP.LocalGroups
