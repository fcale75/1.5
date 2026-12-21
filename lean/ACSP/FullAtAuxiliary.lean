import ACSP.MaximalIntegralGL
import ACSP.SphericalLevel
import ACSP.QuadraticArtin

/-! # Moving a spherical level to full level at a good place -/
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

variable {t : ℕ} [Fact t.Prime]

theorem Standard.full_of_incl (M : Standard L p (N.n p)) (cv : IsCompact (V : Set L.H))
    (incl : ∀ k ∈ L.K p, (L.factor p).incl k ∈ V) : L.Full V p := by
  let O := (p.adicCompletionIntegers F).toSubring
  let ρ := M.chart.symm.toMulEquiv.toMonoidHom.comp ((L.factor p).proj.comp V.toSubgroup.subtype)
  have : CompactSpace V := isCompact_iff_compactSpace.mp cv
  have ct : Continuous ρ :=
    M.chart.symm.continuous.comp ((L.projection p).comp continuous_subtype_val)
  have big (x) (hx : integralGL O x) : x ∈ ρ.range := by
    refine ⟨⟨_,incl _ ((M.integral x).mpr hx)⟩,?_⟩
    change M.chart.symm ((L.factor p).proj ((L.factor p).incl (M.chart x))) = x
    rw [(L.factor p).left,ContinuousMulEquiv.symm_apply_apply]
  have unit (x : p.adicCompletion F) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change x ∈ p.adicCompletionIntegers F ↔ _
    rw [mem_adicCompletionIntegers,← Valued.toNormedField.norm_le_one_iff]
  refine ⟨fun x hx => ?_,incl⟩
  have mem := (M.integral _).mpr (maximal_integral O unit ρ ct big ⟨x,hx⟩)
  change M.chart (M.chart.symm (x p)) ∈ L.K p at mem
  rwa [ContinuousMulEquiv.apply_symm_apply] at mem

theorem Split.move_to_full (s : Split N ℚ_[t]) (M : Standard L s.v (N.n s.v))
    (cu : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ U) :
    ∃ (V : OpenSubgroup L.H) (a : L.H), IsCompact (V : Set L.H) ∧ L.Full V s.v ∧
      Transport U.toSubgroup V.toSubgroup a ∧ ∀ v, v ≠ s.v → (L.factor v).proj a = 1 := by
  let : CompactSpace (L.K s.v).toSubgroup := L.compact s.v
  let ρ := s.chart.symm.toMulEquiv.toMonoidHom.comp (L.K s.v).toSubgroup.subtype
  have ct : Continuous ρ := s.chart.symm.continuous.comp continuous_subtype_val
  obtain ⟨b,hb⟩ := bounded_conjugate ρ fun i j =>
    (Units.continuous_val.comp ct).matrix_elem i j
  let a := s.factor.incl b⁻¹
  let V : OpenSubgroup L.H := OpenSubgroup.comap (MulAut.conj a).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) U
  have cv : IsCompact (V : Set L.H) :=
    ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).isCompact_preimage.mpr cu
  refine ⟨V,a,cv,M.full_of_incl cv ?_,?_,fun v hv => L.disjoint hv (s.chart b⁻¹)⟩
  · intro k hk
    let x : (L.K s.v).toSubgroup := ⟨k,hk⟩
    have int : integralGL (PadicInt.subring t) (b⁻¹ * ρ x * b) := by
      refine ⟨hb x,?_⟩
      rw [Units.inv_eq_val_inv,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,← map_inv]
      exact hb x⁻¹
    have mem := full _ int
    change a * (L.factor s.v).incl k * a⁻¹ ∈ U
    have e : s.factor.incl (ρ x) = (L.factor s.v).incl k :=
      congrArg (L.factor s.v).incl (s.chart.apply_symm_apply k)
    rw [map_mul,map_mul,e] at mem
    unfold a
    rw [← map_inv,inv_inv]
    exact mem
  intro x
  change x ∈ U ↔ a * (a⁻¹*x*a) * a⁻¹ ∈ U
  simp [mul_assoc]

end
end ACSP.LocalGroups
