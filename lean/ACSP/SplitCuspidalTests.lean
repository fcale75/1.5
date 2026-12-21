import ACSP.SplitCuspidalLevel

/-! # The two split places using quadratic reciprocity and cuspidal forms -/
namespace ACSP.LocalGroups.Split
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Hecke
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {t : ℕ} [Fact t.Prime] (R : Points B N)
    {p : LocalGroups.Split N ℚ_[t]} {i : SL ℚ_[t] →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
    (cp : CompactSpace (N.ν.ker ⧸ R.normOne.range))
    (hd : B.definite)
local notation "K₂" => PadicAlgCl 2
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [ProperSpace K]
    [TotallyDisconnectedSpace K] (q : Balls.Local (Coeff 2) N.ν.ker K)
    {r : LocalGroups.Split N K} {C : Reciprocity F}

include hd cp e in
set_option maxHeartbeats 1400000 in
theorem classical_of_cuspidal (norm : B.NormTheorem)
    (ord : N.StandardAlmostEverywhere) (diff : r.v ≠ p.v)
    (eq : ∀ h, r.factor.incl (SpecialLinearGroup.toGL h) = (q.i h).val)
    {b : ℕ} (prime : b.Prime) (odd : Odd b) (over : (b : 𝓞 F) ∈ r.v.asIdeal)
    (forms : p.CuspidalAt C R.diagonal.range r.toPlace GeneralLinearGroup.det
      (principalGL q.d.O q.m)) : p.classicalAt R q i := by
  intro E a U h
  have fin := R.finite_at_level cp hd norm U p.v
  let χ := C.character E.χ E.lc E.trivial
  have big := Norms.good_cofinite ord h.1.1 p.v r.v
  obtain ⟨I,M,hM⟩ := forms.trace_basis (cp := h.1.1)
    (squareFactors_range B R.diagonal) diff (SplitCoordinates.dilation a) h.1.2.2
  choose ρ ct unr eigen depth using hM
  let W : GaloisFamily K₂ I (N.primes U p.v r.v) := {
    decay := by simpa only [Nat.cast_ofNat] using Hecke.padic_small 2
    Γ := Galois F
    frob := fun l => C.frob l.val
    density := by
      apply (C.toFrobeniusPlaces.dense big).mono
      rintro g ⟨l,hl,z⟩
      exact ⟨⟨l,hl⟩,z⟩
    ρ := ρ
    cont := ct
    ε := χ.η
    lc := χ.lc
    atP := C.inertia p.v
    unram := unr
    ramified := E.inertia χ
    wild := C.wild r.v
    cp := isCompact_iff_compactSpace.mp (C.closed r.v).isCompact
    odd H := by
      obtain ⟨n,hn⟩ := C.powers r.v b prime over H
      rw [hn]
      exact odd.pow }
  let op := fun l : N.primes U p.v r.v => Norms.operator h.1.1 l
  refine ⟨{
    finite := fin
    Q := N.primes U p.v r.v
    S := fun l => (op l).S
    a := fun l => (op l).element
    mem := fun l => (op l).inside
    unique := fun l => (op l).unique
    away := ?_
    awayP := ?_
    K := K₂
    σ := (padic_reduction 2).choose
    surj := (padic_reduction 2).choose_spec
    I := I
    W := W
    sign := ?_
    B := M
    eigen := eigen
    inc := r.factor.incl
    restrict := eq
    depth := fun l n sc => depth l n sc }⟩
  · intro l g d hd
    apply (op l).away _ hd
    change (L.factor l.val).proj (q.i g).val = 1
    rw [← eq]
    exact L.disjoint l.property.second (r.chart _)
  · intro l g d hd
    apply (op l).away _ hd
    change (L.factor l.val).proj (i g).val = 1
    rw [← e]
    exact L.disjoint l.property.first (p.chart _)
  intro l d hd'
  have unram : ∀ u ∈ U, normSign N.ν E.χ ((op l).v.incl ((op l).v.proj u)) = false :=
    fun u hu => E.good h l _ (l.property.full.proj u hu)
  exact ((op l).sign (E.sign R hd) unram hd').trans (E.frob h χ l)

end
end ACSP.LocalGroups.Split
