import ACSP.TameTraceConductor
import ACSP.ModTwoOnFactors

/-! # The division-place test with only residual traces at degree-one primes -/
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


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}


/-- The local input at the division prime is nontrivial residual wild action. -/
def TraceOnFactors (e : K₂ ≃+* ℂ) (r : L.Place Dˣ) : Prop :=
  TensorAt P e r (fun _ ρ => WildTraceCriterion r.v ρ)

variable {e : PadicAlgCl 2 ≃+* ℂ}

theorem TraceOnFactors.compatibility (odd : (2 : 𝓞 F) ∉ r.v.asIdeal)
    (forms : TraceOnFactors P e r) : TensorCompatibility P e r := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  obtain ⟨ρ,ct,good,b⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  exact ⟨ρ,ct,good,fun tame => False.elim ((wildTraceCriterion_iff ct odd).mp b tame)⟩

variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)

theorem ModTwoOnFactors.traces (normD : ∀ x, ‖x‖ = C.absolute x)
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (forms : ModTwoOnFactors P C e) : TraceOnFactors P e r := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  obtain ⟨ρ,ct,good,art⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,fun v ne away h sp =>
    SphericalComparison.polynomial sm ad irr ne away h sp (good v ne away),?_⟩
  have move : ∃ u ∈ principalUnits D, τ u ≠ 1 := by
    by_contra! no
    obtain ⟨x,nx⟩ := exists_ne (0 : E)
    exact no_principal_fixed C normD ir large N x nx (fun d hd _ => by rw [no d hd]; rfl)
  obtain ⟨d,last⟩ := last_unit sn move
  obtain ⟨n,pos,val⟩ := last_exponent C normD last
  exact (art d last n pos val).wild_trace (by omega) ct odd

theorem TensorCompatibility.traces (normD : ∀ x, ‖x‖ = C.absolute x)
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (forms : TensorCompatibility P e r) :
    TraceOnFactors P e r := by
  intro X add mod σ inf J sm ad irr χ rat E addE modE finE τ sn ir large factor
  obtain ⟨ρ,ct,good,test⟩ := forms σ inf J sm ad irr χ rat τ sn ir large factor
  refine ⟨ρ,ct,good,(wildTraceCriterion_iff ct odd).mpr ?_⟩
  intro tame
  obtain ⟨y,ny,fix⟩ := test tame
  exact no_principal_fixed (r := r) C normD ir large N y ny (fun d hd _ => fix d hd)

end
end ACSP.LocalGroups
