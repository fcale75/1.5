import ACSP.CuspidalSupport
import ACSP.TameEigenTest

/-! # A single Galois input at an odd division place

The statement is independent of the auxiliary prime. It only concerns
cuspidal simultaneous eigenforms at levels normalized at the division place. -/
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

def CuspidalGaloisAtOdd (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧ MatchesCenter P r.v r.v cv f ρ ∧
      (∀ (t : ℕ) [Fact t.Prime], 3 < t → ∀ s : Split N ℚ_[t],
        (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
        (R).inertia s.v ≤ ρ.ker) ∧
      ((R).wild r.v ≤ ρ.ker → ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
        localAction (G) K₂ div.normalizes d f = f)

theorem CuspidalGaloisAtOdd.tame (h : CuspidalGaloisAtOdd P r) :
    TameEigenTest P r := by
  intro V cv div fin a f hf ne cent
  obtain ⟨ρ,ct,tr,_,_,fix⟩ := h V cv div a f hf ne cent
  exact ⟨ρ,ct,Eventually.of_forall (fun q good => tr ⟨q,good⟩),fix⟩

theorem CuspidalGaloisAtOdd.ordinary (h : CuspidalGaloisAtOdd P r)
    {t : ℕ} [Fact t.Prime] (large : 3 < t) (s : Split N ℚ_[t]) :
    s.OrdinaryForms P r := by
  intro V cv full div fin a f hf nz cent
  obtain ⟨u,g,hg,cg,ng,same,agree⟩ := full_cuspidal_outside P cv hf ⊥ (by simpa using nz)
  obtain ⟨ρ,ct,tr,center,ur,_⟩ := h V cv div u g hg (by simpa using ng) cg
  refine ⟨ρ,ct,ur t large s full,fun q => (agree q).trans (tr _),?_⟩
  filter_upwards [center] with q c
  refine ⟨c.1,fun good => ?_⟩
  let w : N.primes V s.v r.v := ⟨q,good⟩
  let z := N.ν (Norms.operator cv w).element
  obtain ⟨b,hb⟩ := cent z
  have e := same z b.val hb
  have eq : b.val • g = (FiniteIdeles.CentralTwist.centralChar ρ ((R).frob q)).val • g :=
    e.symm.trans (c.2 ⟨good.split,good.odd,good.second,good.second,good.full⟩)
  have nn : g ≠ 0 := by simpa using ng
  exact hb.trans (congrArg (· • f) ((smul_left_injective K₂ nn) eq))

end
end ACSP.LocalGroups
