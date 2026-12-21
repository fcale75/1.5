import ACSP.MovedCuspidalSupport

/-! # Unramifiedness is needed only at good Hecke primes -/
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
local notation "Y" => Classes (G) V.toSubgroup → K₂

def GoodPrimeGalois (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧ MatchesCenter P r.v r.v cv f ρ ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      ((R).wild r.v ≤ ρ.ker → ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
        localAction (G) K₂ div.normalizes d f = f)

theorem GoodPrimeGalois.tame (h : GoodPrimeGalois P r) : TameEigenTest P r := by
  intro V cv div fin a f hf ne cent
  obtain ⟨ρ,ct,tr,_,_,fix⟩ := h V cv div a f hf ne cent
  exact ⟨ρ,ct,Eventually.of_forall (fun q good => tr ⟨q,good⟩),fix⟩

theorem GoodPrimeGalois.ordinary (h : GoodPrimeGalois P r)
    (hd : B.definite) (norm : B.NormTheorem) (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    {t : ℕ} [Fact t.Prime] (s : Split N ℚ_[t]) (M : Standard L s.v (N.n s.v))
    (odd : AwayFromTwo s.v) (ne : r.v ≠ s.v) :
    s.OrdinaryForms P r := by
  intro U cu full div fin e f hf nz cent
  obtain ⟨V,a,cv,hv,tr,away⟩ := s.move_to_full M cu full
  have dv := move_division (away r.v ne) div tr
  have := P.finite_at_level compact hd norm V r.v
  let _ := Fintype.ofFinite (Classes (G) V.toSubgroup)
  obtain ⟨u,g,hg,cg,ng,same,agree⟩ := moved_cuspidal P tr away cu cv hf nz
  obtain ⟨ρ,ct,trace,center,ur,_⟩ := h V cv dv u g hg ng cg
  have good : N.Good V r.v r.v s.v := ⟨⟨M⟩,odd,ne.symm,ne.symm,hv⟩
  refine ⟨ρ,ct,ur ⟨s.v,good⟩,fun q => (agree q).trans (trace _),?_⟩
  filter_upwards [center] with q c
  refine ⟨c.1,fun ok => ?_⟩
  let w : N.primes U s.v r.v := ⟨q,ok⟩
  let z := N.ν (Norms.operator cu w).element
  obtain ⟨b,hb⟩ := cent z
  have eq : b.val • g = (FiniteIdeles.CentralTwist.centralChar ρ ((R).frob q)).val • g :=
    (same z b.val hb).symm.trans (c.2 (restored tr away w).property)
  exact hb.trans (congrArg (· • f) ((smul_left_injective K₂ ng) eq))

end
end ACSP.LocalGroups
