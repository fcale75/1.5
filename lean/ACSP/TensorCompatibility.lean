import ACSP.RealizedCharacter
import ACSP.CuspidalPolynomial
import ACSP.AwayMultiplicity
import ACSP.QuaternionHecke
import ACSP.ClassicalAtSplit

/-! # Tame compatibility for an actual local tensor factor

Only the implication from trivial wild action to a principal-unit fixed
vector is used. No numerical conductor formula is needed here.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

def TensorCompatibility (e : K₂ ≃+* ℂ) (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → ∀ J : Realization (G) σ e,
    ∀ (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤),
    ∀ χ : FiniteCharacter J P.scalar, (∀ u : Fˣ, χ.χ ((data F).δ u) = 1) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (v : Pl) (ne : v ≠ r.v) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
          (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x),
          (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
            satakePolynomial (N := N) sm ad irr ne odd h sp) ∧
        ( (R).wild r.v ≤ ρ.ker → ∃ y : E, y ≠ 0 ∧ ∀ d ∈ principalUnits D, τ d y = y )

variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

theorem TensorCompatibility.polynomial (normD : ∀ x, ‖x‖ = C.absolute x)
    (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    {e : K₂ ≃+* ℂ} (forms : TensorCompatibility P e r) : CuspidalPolynomial P r := by
  intro X add mod σ inf occurs sm ad irr char
  obtain ⟨M⟩ := occurs
  let Y : L.Box := ⟨L.K,fun q => isCompact_iff_compactSpace.mpr (L.compact q),
    Eventually.of_forall (fun _ => rfl)⟩
  let dataClass : ClassData (G) := ⟨squareFactors_range B P.diagonal,
    fun U => P.finite_at_level compact hd norm U r.v,Y.level,Y.level_compact⟩
  let J := M.realization dataClass e
  have : Nontrivial X := by
    by_contra! hs
    exact inf (by infer_instance)
  obtain ⟨χ⟩ := J.character P.scalar P.scalar_continuous char
  have rat (u : Fˣ) : χ.χ ((data F).δ u) = 1 :=
    χ.trivial _ ⟨scalarUnits F A u,(P.scalars.rational u).symm⟩
  intro E addE modE finE τ sn ir large cover
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  have : LocallyCompactSpace L.H := Y.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (Y.level.isOpen.mem_nhds Y.level.one_mem)
  have factor := tensor_factor r.factor σ τ r.inc r.pr sm ad irr sn ir cover
  obtain ⟨ρ,ct,good,depth⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,good,fun tame => ?_⟩
  obtain ⟨y,ny,fix⟩ := depth tame
  exact no_principal_fixed (r := r) C normD ir large N y ny (fun d hd _ => fix d hd)

end
end ACSP.LocalGroups

