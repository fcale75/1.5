import ACSP.SplitEigenforms

/-! # From an eigenbasis and reciprocity to the two-place Hecke argument -/
namespace ACSP.LocalGroups.Split
open Sp Sp.Line NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F K k : Type} [Field F] [NumberField F] [Field K] [TopologicalSpace K] [Field k]
    {t : ℕ} [Fact t.Prime]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : Split N ℚ_[t]} {r : Split N K} {O : Subring K} {m : ℕ}
    {i : SL ℚ_[t] →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
    (E : p.RamifiedSign) {a : ℚ_[t]ˣ} (h : (p.adjusted a).levelsAt (PadicInt.subring t) E.χ U)
local notation "ε" => normSign N.ν (RamifiedSign.χ E)

theorem RamifiedSign.inertia (C : Associated R E.χ) :
    ∃ g ∈ R.inertia p.v, bit (C.η g) = true := by
  obtain ⟨g,hg,ram⟩ := E.ram
  have op : IsOpen (PadicInt.subring t : Set ℚ_[t]) := by
    change IsOpen {x : ℚ_[t] | ‖x‖ ≤ 1}
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : ℚ_[t]) one_ne_zero
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  exact C.ramified _ (p.determinant.support g) (hg.norm_unit op N.continuous p.inc) ram

include h in
theorem RamifiedSign.good {s : HeightOneSpectrum (𝓞 F)} (q : N.primes U p.v s)
    (g : L.G q.val) (hg : g ∈ L.K q.val) :
    (ε) ((L.factor q.val).incl g) = false := by
  apply h.2 _ (q.property.full.incl g hg)
  change (p.adjusted a).chart.symm ((L.factor p.v).proj ((L.factor q.val).incl g)) = 1
  rw [L.disjoint q.property.first.symm]
  exact map_one (p.adjusted a).chart.symm

theorem RamifiedSign.frob (C : Associated R E.χ) {s : HeightOneSpectrum (𝓞 F)}
    (q : N.primes U p.v s) :
    (ε) (Norms.operator h.1.1 q).element = bit (C.η (R.frob q.val)) := by
  apply C.at_prime ⟨Norms.away_operator h.1.1 q,Norms.norm_operator h.1.1 q⟩
  intro z hz hu
  obtain ⟨g,hg,rfl⟩ := Norms.realize_unit q.property.split.some z hz hu
  exact E.good h q g hg

def RamifiedSign.family (ord : N.StandardAlmostEverywhere)
    (B : SplitEigenforms k N R Γ p.v r O m h.1.1)
    {b : ℕ} (prime : b.Prime) (odd : Odd b) (over : (b : 𝓞 F) ∈ r.v.asIdeal) :
    ClassicalFamily k N.ν.ker.subtype i r.factor.incl GeneralLinearGroup.det
      (principalGL O m) Γ U.toSubgroup (ε) where
  Q := N.primes U p.v r.v
  place := Norms.operator h.1.1
  first q g := by
    change (L.factor q.val).proj (i g).val = 1
    rw [← e]
    exact L.disjoint q.property.first (p.chart (SpecialLinearGroup.toGL g))
  second q y := L.disjoint q.property.second (r.chart y)
  unram q u hu := E.good h q _ (q.property.full.proj u hu)
  spectrum :=
    let C := R.character E.χ E.lc E.trivial
    B.spectrum C (Norms.good_cofinite ord h.1.1 p.v r.v)
      (E.inertia C) prime odd over (E.frob h C)

end
end ACSP.LocalGroups.Split
