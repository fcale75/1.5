import ACSP.TameHeckeBasis
import ACSP.TameTraceTransfer

/-! # The tame comparison need only concern cuspidal eigenforms -/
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
open QuadraticForms ClassSet.CentralTwist FiniteIdeles.CentralTwist Weil
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂

/-- One attached representation for a simultaneous cuspidal eigenform suffices.
The local implication concerns only this representation. -/
def TameEigenTest (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    ∃ σ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (σ g).val i j)) ∧
      (∀ᶠ q in cofinite, ∀ h : N.Good V r.v r.v q, a ⟨q,h⟩ = (σ ((R).frob q)).val.trace) ∧
      ((R).wild r.v ≤ σ.ker → ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
        localAction (G) K₂ div.normalizes d f = f)

variable (cv : IsCompact (V : Set L.H)) (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)

include ord prime odd over in
theorem TameEigenTest.fixed [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (test : TameEigenTest P r) (div : DivisionLevel r.factor V.toSubgroup)
    {f : Classes (G) V.toSubgroup → K₂} {ρ : Galois F →* GL (Fin 2) K₂}
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (tame : (R).wild r.v ≤ ρ.ker)
    (matchF : MatchesAway N (G) r.v cv f ρ)
    (d : Dˣ) (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1) :
    localAction (G) K₂ div.normalizes d f = f := by
  obtain ⟨I,b,a,eig,kind⟩ := cuspidal_basis P cv r
  let T := (localAction (G) K₂ div.normalizes d).toLinearMap
  suffices f ∈ LinearMap.ker (T - LinearMap.id) from
    sub_eq_zero.mp (LinearMap.mem_ker.mp this)
  apply EigenSupport.mem b
  intro i hi
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  rcases kind i with norm|⟨hf,cent⟩
  · obtain ⟨χ,hχ⟩ := norm
    change translate K₂ (G) V.toSubgroup (r.factor.incl d) (b i) = b i
    funext u
    rw [← out_eq' u,translate_apply (div.normalizes d),hχ,hχ,map_mul,Place.trivial_norm one,mul_one]
  obtain ⟨σ,cs,tr,fix⟩ := test V cv div (a i) (b i) hf (b.ne_zero i) cent
  refine fix (tame_of_traces prime odd over ct cs ?_ tame) d hd one
  filter_upwards [tr,matchF,Norms.good_cofinite ord cv r.v r.v] with q ht hm good
  rw [← ht good]
  exact (EigenSupport.coefficient b _ (fun j => a j ⟨q,good⟩)
    (fun j => eig j ⟨q,good⟩) (hm.2 good) hi).symm

include ord in
theorem MatchesAway.pull (cu : IsCompact (U : Set L.H)) (h : OnlyAt r V U)
    {f : Classes Γ U.toSubgroup → K₂} {ρ : Galois F →* GL (Fin 2) K₂}
    (matchF : MatchesAway N Γ r.v cu f ρ) :
    MatchesAway N Γ r.v cv (f ∘ forgetLevel Γ V.toSubgroup U.toSubgroup) ρ := by
  filter_upwards [matchF,Norms.good_cofinite ord cu r.v r.v] with q hm good
  refine ⟨hm.1,fun hv => ?_⟩
  have e := h.pull cu cv (⟨q,good⟩ : N.primes U r.v r.v) f
  rw [hm.2 good] at e
  exact e

include ord prime odd over in
theorem TameEigenTest.all [IsUltrametricDist D] (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    (test : TameEigenTest P r) : TameClassTest N (G) r := by
  intro U cu f ρ ct tame matchF d pd one x
  obtain ⟨V,h,cp,div⟩ := r.refine_division cu
  have := P.finite_at_level compact hd norm V r.v
  let _ := Fintype.ofFinite (Classes (G) V.toSubgroup)
  have e := test.fixed P cp ord prime odd over div ct tame (matchF.pull cp ord cu h) d pd one
  let g := f ∘ forgetLevel (G) V.toSubgroup U.toSubgroup
  change translate K₂ (G) V.toSubgroup (r.factor.incl d) g = g at e
  have atx := congrFun e (DoubleCoset.mk (G) V.toSubgroup x)
  rw [translate_apply (div.normalizes d)] at atx
  simpa only [g,Function.comp_apply,forgetLevel_mk h.le] using atx

end
end ACSP.LocalGroups
