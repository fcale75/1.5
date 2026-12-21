import ACSP.NormLocalCharacter

/-!
# Local units at the two kinds of maximal levels

At a good prime we use the given integral chart. At the distinguished
split prime we transport the units into the chosen p-adic coordinates.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p r : HeightOneSpectrum (𝓞 F)}
    {K : Type} [Field K]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}

def Norms.UnitLevel (N : Norms (F := F) L) (U : OpenSubgroup L.H)
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ u ∈ localUnits v, ∃ g, (L.factor v).incl g ∈ U ∧ N.n v g = u

theorem NormForm.unramified (h : NormForm N χ f) (l : N.UnitLevel U p)
    {z : 𝔸ᶠ[F]ˣ} (sup : Supported p z) (unit : z ∈ (integral F).units) : χ z = 1 := by
  obtain ⟨g,hg,eq⟩ := l (component p z) ⟨unit.1 p,unit.2 p⟩
  have e : component p (N.ν ((L.factor p).incl g)) = component p z := by
    rw [N.at_place,← eq]
    exact congrArg (N.n p) ((L.factor p).left g)
  have same := congrArg (atOnePlace p) e
  rw [atOnePlace_eq _ (N.support _ _),atOnePlace_eq _ sup] at same
  rw [← same]
  exact h.trivial (Or.inr hg)

theorem Norms.good_units (q : N.primes U p r) : N.UnitLevel U q.val := by
  intro u hu
  obtain ⟨g,hg,e⟩ := q.property.split.some.units u hu
  exact ⟨g,q.property.full.incl _ hg,e⟩

variable {t : ℕ} [Fact t.Prime] (s : Split N ℚ_[t])

theorem Split.integer (ct : Continuous s.field.symm) {x : s.v.adicCompletion F}
    (hx : x ∈ s.v.adicCompletionIntegers F) : s.field.symm x ∈ PadicInt.subring t := by
  let O := s.v.adicCompletionIntegers F
  have cp : IsCompact (O : Set (s.v.adicCompletion F)) :=
    isCompact_iff_compactSpace.mpr (local_compact s.v)
  obtain ⟨y,hy,max⟩ := cp.exists_isMaxOn ⟨1,O.one_mem⟩ ct.norm.continuousOn
  have big : (1 : ℝ) ≤ ‖s.field.symm y‖ := by
    have h : ‖s.field.symm 1‖ ≤ ‖s.field.symm y‖ := max O.one_mem
    simpa only [map_one,norm_one] using h
  have le : ‖s.field.symm (x*y)‖ ≤ ‖s.field.symm y‖ := max (O.mul_mem x y hx hy)
  rw [map_mul,norm_mul] at le
  exact (mul_le_mul_iff_left₀ (zero_lt_one.trans_le big)).mp (by rwa [one_mul])

theorem Split.units (ct : Continuous s.field.symm)
    (full : ∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) :
    N.UnitLevel U s.v := by
  intro u hu
  let a := Units.map s.field.symm.toMonoidHom u
  let g := SplitCoordinates.dilation a
  have entries (x : ℚ_[t]ˣ) (hx : x.val ∈ PadicInt.subring t) (i j : Fin 2) :
      Sp.Line.scale x i j ∈ PadicInt.subring t := by
    fin_cases i <;> fin_cases j <;>
      first | exact hx | exact (PadicInt.subring t).zero_mem | exact (PadicInt.subring t).one_mem
  refine ⟨s.chart g,full g ⟨entries a (s.integer ct hu.1),entries a⁻¹ (s.integer ct hu.2)⟩,?_⟩
  have e : g.val.det = s.field.symm u.val := by
    change (Sp.Line.scale a).det = _
    simp only [Sp.Line.scale,det_fin_two]
    simp [a]
  apply Units.ext
  rw [s.det,e,RingEquiv.apply_symm_apply]

end
end ACSP.LocalGroups
