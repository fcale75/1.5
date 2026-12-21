import ACSP.TransferredHeckeData

/-! # Quaternionic transfer, good Euler factors and compatibility at one odd prime -/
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
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)


/-- These are the two properties used of a family of Hecke systems.
Neither assertion involves a quaternion algebra. -/
def goodAttachment {v : HeightOneSpectrum (𝓞 F)}
    (S : Set (HeckeDataAt v)) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ h ∈ S, ∃ ρ, h.atGood e ρ

def wildCompatibility {v : HeightOneSpectrum (𝓞 F)}
    (S : Set (HeckeDataAt v)) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ h ∈ S, h.atWild e

/-- Transfer to the specified family of Hecke systems. This is a
complex automorphic assertion independent of any 2-adic realization. -/
def transferAtLevel (P : Points B N) (S : Set (HeckeDataAt r.v)) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H)),
    Finite (Classes P.diagonal.range U.toSubgroup) →
    ∀ f : L.H → ℂ, f ≠ 0 → (∀ g ∈ U, ∀ y, f (y*g) = f y) →
    let W := cyclic (regular L.H ℂ) f
    ComplexConstituent P.diagonal.range W →
    (∀ v, (∃ h ∈ W, h ≠ 0 ∧ sphericalFunction L v h) → L.Full U v) →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u y, f (y * P.scalar u) = (χ u).val * f y) →
    (∃ d ∈ principalUnits D, r.localNorm N d = 1 ∧ ∃ y, f (y*r.factor.incl d) ≠ f y) →
    ∀ a, levelEigen N r.v cp f a →
    ∃ h ∈ S, parameterOf (r := r) C f h.localData ∧
      ∀ q : N.primes U r.v r.v, q.val ∈ h.good ∧ h.a q.val = a q ∧
        h.central q.val = χ (N.ν (Norms.operator cp q).element)

theorem transferAtLevel.oneLevel [ProperSpace D] [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) {P : Points B N} {e : K₂ ≃+* ℂ}
    {S : Set (HeckeDataAt r.v)} (transfer : transferAtLevel (r := r) C P S)
    (good : goodAttachment S e) (localMatch : wildCompatibility S e) :
    OneLevelGalois P r e := by
  intro U cp fin f nf fix W c full χ sm fc rat sc moved a eigen
  obtain ⟨h,mem,localData,values⟩ := transfer U cp fin f nf fix c full χ sm fc rat sc moved a eigen
  obtain ⟨ρ,atGood⟩ := good h mem
  refine ⟨ρ,atGood.1,?_,fun tame =>
    parameterOf.fixed C norm nf c localData (atGood.tame (localMatch h mem) tame)⟩
  intro q
  obtain ⟨ok,tr,cent⟩ := values q
  obtain ⟨trace,det⟩ := atGood.values ok
  exact ⟨(atGood.2 _ ok).1,trace.trans tr,by rw [det,cent]⟩

end
end ACSP.LocalGroups
