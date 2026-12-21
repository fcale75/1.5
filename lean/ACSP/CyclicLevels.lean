import ACSP.CyclicComparison
import ACSP.CyclicTransport
import ACSP.SphericalLevel
import ACSP.ComparisonAtLevel

/-! # The cuspidal comparison at every conjugate of the standard split level -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [NormedDivisionRing D]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place Dˣ} {cp : IsCompact (U : Set L.H)}
    {cv : IsCompact (V : Set L.H)} {a : L.H}
local notation "K₂" => PadicAlgCl 2
local notation "O₂" => order K₂

variable {d : Dˣ} {n : ℕ} {b : O₂}
    (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1) (ne : r.v ≠ p)
    (div : DivisionLevel r.factor U.toSubgroup)

include away ne div in
theorem AdjustedForm.transport {f : Classes Γ V.toSubgroup → K₂}
    (hf : AdjustedForm N R p r d n b cv f) :
    AdjustedForm N R p r d n b cp (h.move Γ K₂ f) := by
  obtain ⟨ρ,ct,unr,eig,fix⟩ := hf
  have ha : r.factor.proj a = 1 := by
    change r.chart.symm ((L.factor r.v).proj a) = 1
    rw [away _ ne,map_one]
  have comm := r.factor.apart d a ha
  have normal := (h.division_level ha div).normalizes d
  refine ⟨ρ,ct,unr,?_,?_⟩
  · intro q
    rw [h.adjusted_move comm (div.normalizes d) normal _ _ _ _ _ (same_operator h away cp cv q),
      eig,map_smul]
    rfl
  intro sc
  rw [h.translate_move comm (div.normalizes d) normal,fix sc]

include h away ne div in
theorem adjusted_span_transport
    (sp : Submodule.span K₂ {f : Classes Γ V.toSubgroup → K₂ | AdjustedForm N R p r d n b cv f} = ⊤) :
    Submodule.span K₂ {f : Classes Γ U.toSubgroup → K₂ | AdjustedForm N R p r d n b cp f} = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f,rfl⟩ := (h.move Γ K₂).surjective x
  let W := Submodule.span K₂ {f : Classes Γ U.toSubgroup → K₂ | AdjustedForm N R p r d n b cp f}
  suffices W.comap (h.move Γ K₂).toLinearMap = ⊤ by
    change f ∈ W.comap (h.move Γ K₂).toLinearMap
    rw [this]
    exact Submodule.mem_top
  apply top_unique
  rw [← sp]
  exact Submodule.span_le.mpr fun _ hf =>
    Submodule.subset_span (AdjustedForm.transport h away ne div hf)

variable [IsUltrametricDist D] {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}

def Split.MovingForms (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    ∀ (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes Γ V.toSubgroup)],
      MovingConstituents N R Γ s.v r cv div

theorem Split.ProjectiveForms.moving (forms : s.ProjectiveForms R Γ r) :
    s.MovingForms R Γ r := by
  intro V cv full dv fin
  exact (forms V cv full dv).moving

theorem Split.MovingForms.comparison (forms : s.MovingForms R Γ r)
    (sq : SquareFactors Γ) (distinct : r.v ≠ s.v)
    (z : GL (Fin 2) ℚ_[t]) (compact : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g →
      s.factor.incl ((MulAut.conj z).symm g) ∈ U) :
    s.ComparisonAt R Γ r U := by
  intro T grp e i u d χ C atSL trivial sgn apart good ram l prime odd over decay fin divU eq hd norm
  obtain ⟨V,a,cv,mem,tr,off⟩ := s.standard_level z U compact full
  have ha : r.factor.proj a = 1 := by
    change r.chart.symm ((L.factor r.v).proj a) = 1
    rw [off _ distinct,map_one]
  have divV := tr.division_level ha divU
  have surj : Function.Surjective (Transport.shiftClasses (U := U.toSubgroup)
      (V := V.toSubgroup) (a := a) Γ) := by
    intro x
    exact ⟨DoubleCoset.mk Γ U.toSubgroup (x.out*a⁻¹),by rw [tr.shift_mk,inv_mul_cancel_right,out_eq']⟩
  let _ := Fintype.ofFinite (Classes Γ U.toSubgroup)
  have : Finite (Classes Γ V.toSubgroup) := Finite.of_surjective _ surj
  let _ := Fintype.ofFinite (Classes Γ V.toSubgroup)
  obtain ⟨n,period,hn⟩ := principal_period (U := U.toSubgroup) odd decay hd r.inc U.isOpen
  obtain ⟨b,ib⟩ := inverse_odd (K := K₂) (by simpa only [Nat.cast_ofNat] using padic_small 2) period
  have hV := (tr.mem_commuting ((r.factor.apart d a ha).pow_left n)).mp hn
  have sp := (forms V cv mem divV).adjusted_span sq hd (eq.symm ▸ norm) period hV ib
  exact adjusted_comparison (cv := compact) s C atSL trivial sgn apart good ram prime odd over
    eq (divU.normalizes d) period hn ib (adjusted_span_transport tr off distinct divU sp)

theorem Split.ProjectiveForms.comparison (forms : s.ProjectiveForms R Γ r)
    (sq : SquareFactors Γ) (distinct : r.v ≠ s.v)
    (z : GL (Fin 2) ℚ_[t]) (compact : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g →
      s.factor.incl ((MulAut.conj z).symm g) ∈ U) :
    s.ComparisonAt R Γ r U := by
  exact forms.moving.comparison sq distinct z compact full

end
end ACSP.LocalGroups
