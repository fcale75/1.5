import ACSP.SplitHeckeFamily

/-!
# The classical inputs for the split case

A basis at a fixed level is chosen independently of the ramified
quadratic character. The latter is attached by reciprocity in the proof.
-/
namespace ACSP.LocalGroups
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {t : ℕ} [Fact t.Prime] (R : Points B N)
    (p : LocalGroups.Split N ℚ_[t]) {i : SL ℚ_[t] →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
    (cp : CompactSpace (N.ν.ker ⧸ R.normOne.range))
    (hd : B.definite) (ch : Chevalley F)
local notation "T" => N.ν.ker
local notation "O" => PadicInt.subring t
local notation "k" => Coeff 2

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [ProperSpace K]
    [TotallyDisconnectedSpace K] (j : SL K →* N.ν.ker)
    (q : Balls.Local (Coeff 2) N.ν.ker K)

variable (r : LocalGroups.Split N K) (C : Reciprocity F)

def Split.formsAt : Prop :=
  ∀ a : ℚ_[t]ˣ, ∀ U : OpenSubgroup L.H, ∀ compact : IsCompact (U : Set L.H),
    (∀ g, integralGL O g → (p.adjusted a).factor.incl g ∈ U) →
    Nonempty (SplitEigenforms k N C R.diagonal.range p.v r q.d.O q.m compact)

include hd cp in
theorem Points.finite_at_level (norm : B.NormTheorem) (U : OpenSubgroup L.H)
    (v : HeightOneSpectrum (𝓞 F)) : Finite (Classes R.diagonal.range U.toSubgroup) := by
  have compact : CompactClasses (R.diagonal.range.map N.ν) := by
    apply (FiniteIdeles.data F).classes
    intro a pos
    obtain ⟨x,rfl⟩ := (B.norm_units_iff hd norm a).mpr pos
    exact ⟨R.diagonal x,⟨x,rfl⟩,R.rational_norm x⟩
  exact (R.lineKernel cp v).finite_of_open_norm compact
    (open_norm N.ν N.continuous N.onto) U.isOpen

include hd cp e in
theorem Split.classical_of_forms (norm : B.NormTheorem)
    (ord : N.StandardAlmostEverywhere)
    (eq : ∀ h, r.factor.incl (SpecialLinearGroup.toGL h) = (q.i h).val)
    {b : ℕ} (prime : b.Prime) (odd : Odd b) (over : (b : 𝓞 F) ∈ r.v.asIdeal)
    (forms : p.formsAt R q r C) : p.classicalAt R q i := by
  intro E a U h
  obtain ⟨eigen⟩ := forms a U h.1.1 h.1.2.2
  exact ⟨(E.family e h ord eigen prime odd over).split
    (R.finite_at_level cp hd norm U p.v) (E.sign R hd) eq⟩

end
end ACSP.LocalGroups
