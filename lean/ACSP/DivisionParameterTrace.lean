import ACSP.DivisionTwistRatio
import ACSP.WildSwanTrace
import ACSP.CuspidalConductor
import ACSP.TensorCompatibility

/-! # From the two local factors to nontrivial wild inertia -/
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


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)
    {E : Type} [AddCommGroup E] [Module (PadicAlgCl 2) E]
    {τ : Dˣ →* E ≃ₗ[PadicAlgCl 2] E} {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

/-- On the local parameter side only the wild action is needed. The
remaining contribution to the exponent is at most the dimension two. -/
def ParameterTrace (τ : Dˣ →* E ≃ₗ[PadicAlgCl 2] E)
    (ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)) : Prop :=
  ∃ (φ : LocalInertia.wild (r.v.adicCompletion F) →* GL (Fin 2) K₂)
    (s b : ℕ) (ψ : r.v.adicCompletion F →+ Additive (PadicAlgCl 2)ˣ) (q : (PadicAlgCl 2)ˣ),
    LocalInertia.WildSwan φ s ∧ b ≤ 2 ∧
    PrimitiveLocal (F := F) (v := r.v) (k := K₂) ψ ∧ TwistRatio C ψ τ q (b+s) ∧
    ∀ g, (φ g).val.trace = (ρ ((R).decomposition r.v g.val)).val.trace

variable [IsUltrametricDist D] [ProperSpace D] [Nontrivial E] [FiniteDimensional (PadicAlgCl 2) E]
    (normD : ∀ x, ‖x‖ = C.absolute x) (odd : AwayFromTwo r.v)
    (sm : Smooth τ) (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (move : ∃ u ∈ principalUnits D, τ u ≠ 1)

include normD odd sm irr move in
theorem ParameterTrace.detect (matchAt : ParameterTrace C τ ρ) :
    ∃ g ∈ (R).wild r.v, (ρ g).val.trace ≠ 2 := by
  obtain ⟨φ,s,b,ψ,q,sw,le,hp,ratio,tr⟩ := matchAt
  have high := (unique_fourier_exponent C normD irr odd sm move).2 (b+s)
    ((twistRatio_iff C normD odd hp irr sm move).mp ratio)
  obtain ⟨g,h⟩ := sw.trace_ne _ (by omega)
  exact ⟨_,⟨g.val,g.property,rfl⟩,(tr g) ▸ h⟩

include normD odd sm irr move in
theorem ParameterTrace.of_artin (compat : ∀ a, FourierExponent C τ a → ArtinAt r.v ρ a) :
    ParameterTrace C τ ρ := by
  obtain ⟨⟨a,ha,_⟩,_⟩ := unique_fourier_exponent C normD irr odd sm move
  obtain ⟨s,sw,eq⟩ := compat a ha
  obtain ⟨ψ,hp⟩ := primitive_local (F := F) (v := r.v) (k := K₂)
  refine ⟨_,s,2 - Module.finrank K₂ (LocalInertia.fixedColumns
    (ρ.comp ((R).decomposition r.v)) (LocalInertia.inertia (r.v.adicCompletion F))),
    ψ,1,sw.restrict_wild,Nat.sub_le _ _,hp,?_,fun _ => rfl⟩
  rw [← eq]
  exact (twistRatio_iff C normD odd hp irr sm move).mpr ha

end
end ACSP.LocalGroups
