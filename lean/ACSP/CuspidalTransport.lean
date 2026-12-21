import ACSP.FullAtAuxiliary
import ACSP.CuspidalGaloisAtOdd

/-! # A cuspidal vector still has a cuspidal component after conjugating the level -/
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
variable {a : L.H} (h : Transport U.toSubgroup V.toSubgroup a)

theorem OrthogonalToNorms.outside [Fintype (Classes Γ U.toSubgroup)]
    (cp : IsCompact (U : Set L.H)) (sq : SquareFactors Γ)
    {f : Classes Γ U.toSubgroup → K₂} (ort : OrthogonalToNorms (U := U) N f)
    (nz : f ≠ 0) : f ∉ Submodule.span K₂ (normForms N Γ U K₂) := by
  classical
  have := (N.independent cp sq K₂).finite
  let _ := Fintype.ofFinite (normForms N Γ U K₂)
  let pr : Module.End K₂ (Classes Γ U.toSubgroup → K₂) :=
    ∑ g : normForms N Γ U K₂, (classCoefficient (U := U) g.val).smulRight g.val
  have sub : Submodule.span K₂ (normForms N Γ U K₂) ≤ LinearMap.ker (pr - LinearMap.id) := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.mem_ker.mpr
    change pr x - x = 0
    apply sub_eq_zero.mpr
    obtain ⟨χ,hχ⟩ := hx
    let i : normForms N Γ U K₂ := ⟨x,χ,hχ⟩
    unfold pr
    rw [LinearMap.sum_apply,Finset.sum_eq_single i]
    · change classCoefficient (U := U) x x • x = x
      rw [hχ.coefficient (wholeCoset cp 1),one_smul]
    · intro j _ ne
      obtain ⟨ψ,hψ⟩ := j.property
      rw [LinearMap.smulRight_apply,hψ.orthogonal cp sq hχ (fun eq => ne (Subtype.ext eq)),zero_smul]
    simp
  intro mem
  have e : pr f = f := sub_eq_zero.mp (LinearMap.mem_ker.mp (sub mem))
  apply nz
  rw [← e]
  simp only [pr,LinearMap.sum_apply,LinearMap.smulRight_apply]
  exact Finset.sum_eq_zero fun g _ => by rw [ort g,zero_smul]

theorem move_norm_span :
    Submodule.span K₂ (normForms N Γ V K₂) ≤
      (Submodule.span K₂ (normForms N Γ U K₂)).comap (h.move Γ K₂).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro f ⟨χ,hχ⟩
  let b := (χ (N.ν a)).val
  let g := h.move Γ K₂ f
  have form : NormForm (U := U) N χ (b⁻¹ • g) := by
    intro x
    change b⁻¹ * h.move Γ K₂ f (DoubleCoset.mk Γ U.toSubgroup x) = _
    rw [h.move_mk,hχ,map_mul,map_mul,Units.val_mul,mul_comm _ (χ (N.ν a)).val]
    exact inv_mul_cancel_left₀ (χ (N.ν a)).ne_zero _
  change g ∈ Submodule.span K₂ (normForms N Γ U K₂)
  have mem := (Submodule.span K₂ (normForms N Γ U K₂)).smul_mem b
    (Submodule.subset_span (show b⁻¹ • g ∈ normForms N Γ U K₂ from ⟨χ,form⟩))
  rwa [smul_inv_smul₀ (show b ≠ 0 from (χ (N.ν a)).ne_zero)] at mem

omit [NumberField F] in
theorem move_division (away : (L.factor r.v).proj a = 1)
    (div : DivisionLevel r.factor U.toSubgroup) (tr : Transport U.toSubgroup V.toSubgroup a) :
    DivisionLevel r.factor V.toSubgroup := by
  have eq (g) : r.factor.incl g ∈ U.toSubgroup ↔ r.factor.incl g ∈ V.toSubgroup := by
    have comm : Commute (r.factor.incl g) a := (L.factor r.v).apart _ _ away
    rw [tr,mul_assoc,comm.eq,inv_mul_cancel_left]
  constructor
  · intro v hv
    have hv' := (tr.inv v).mp hv
    rw [inv_inv] at hv'
    have ha : r.factor.proj a = 1 := by
      change r.chart.symm ((L.factor r.v).proj a) = 1
      rw [away,map_one]
    have e := div.factor _ hv'
    rw [map_mul r.factor.proj,map_mul r.factor.proj,map_inv,ha,one_mul,inv_one,mul_one] at e
    exact (eq _).mp e
  obtain ⟨b,hb⟩ := div.ball
  exact ⟨b,fun x => (eq x).symm.trans (hb x)⟩

end
end ACSP.LocalGroups
