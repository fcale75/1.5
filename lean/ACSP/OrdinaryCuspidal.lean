import ACSP.CuspidalCenter

/-! # Projective compatibility from simultaneous Hecke eigenforms and tame comparison -/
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

/-- The Galois attachment for an eigenform for T and the center.
There is no condition here on the action at the division prime. -/
def HeckeAttachment (p : Pl) (r : L.Place Dˣ) {V : OpenSubgroup L.H}
    [Fintype (Classes P.diagonal.range V.toSubgroup)] (cv : IsCompact (V : Set L.H)) : Prop :=
  ∀ (a : N.primes V p r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace N (G) cv a → f ≠ 0 → CentralEigen P f →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (R).inertia p ≤ ρ.ker ∧ (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      MatchesCenter P p r.v cv f ρ

variable [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (cv : IsCompact (V : Set L.H))

theorem HeckeAttachment.projective (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (test : TameClassTest N (G) r) (div : DivisionLevel r.factor V.toSubgroup)
    (h : HeckeAttachment P p r cv) :
    ProjectiveConstituents N (R) (G) p r cv div := by
  intro a W sub ne _ _
  have sq := squareFactors_range B P.diagonal
  obtain ⟨y,hy,ny⟩ := (Submodule.ne_bot_iff _).mp ne
  by_cases fixed : ∀ d ∈ principalUnits D, r.localNorm N d = 1 →
      localAction (G) K₂ div.normalizes d y = y
  · have out : ¬ cuspSpace N (G) cv a ≤ ⊥ := fun le =>
      ny (by simpa using le (sub hy))
    obtain ⟨f,hf,central,nf⟩ := central_outside P cv sq ⊥ out
    obtain ⟨ρ,ct,ur,tr,_⟩ := h a f hf (fun eq => nf (by simp [eq])) central
    exact ⟨ρ,ct,ur,tr,fun _ => ⟨y,hy,ny,fixed⟩⟩
  push Not at fixed
  obtain ⟨d,hd,one,moves⟩ := fixed
  let T := (localAction (G) K₂ div.normalizes d).toLinearMap
  let M := LinearMap.ker (T - LinearMap.id)
  have out : ¬ cuspSpace N (G) cv a ≤ M := fun le =>
    moves (sub_eq_zero.mp (LinearMap.mem_ker.mp (le (sub hy))))
  obtain ⟨f,hf,central,nf⟩ := central_outside P cv sq M out
  obtain ⟨ρ,ct,ur,tr,center⟩ := h a f hf (fun eq => nf (eq.symm ▸ M.zero_mem)) central
  refine ⟨ρ,ct,ur,tr,fun sc => False.elim (nf (LinearMap.mem_ker.mpr ?_))⟩
  exact sub_eq_zero.mpr (test.scalar_fixed P cv ord prime odd over div center hf.2 tr ct sc d hd one)

variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

def Split.OrdinaryForms (s : Split N ℚ_[t]) (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    ∀ (_ : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)],
      HeckeAttachment P s.v r cv

theorem Split.OrdinaryForms.projective (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (test : TameClassTest N (G) r) (forms : s.OrdinaryForms P r) :
    s.ProjectiveForms (R) (G) r := by
  intro U cp full div fin
  exact (forms U cp full div).projective P cp ord prime odd over test div

end
end ACSP.LocalGroups
