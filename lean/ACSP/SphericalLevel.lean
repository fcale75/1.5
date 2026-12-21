import ACSP.MoveEigenforms

/-!
# Moving the split level to the standard maximal compact

The translating element has only one nontrivial component. This
also works for levels with dependencies between different places.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke DoubleCoset
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D k : Type} [Field F] [NumberField F] [NormedDivisionRing D] [Field k]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {r : L.Place Dˣ} {cp : IsCompact (U : Set L.H)}
    {cv : IsCompact (V : Set L.H)} {a : L.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable {t : ℕ} [Fact t.Prime] (s : Split N ℚ_[t])

def Split.Spherical (k : Type) [Field k] (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)),
    (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) →
    Nonempty (Eigenforms k N R Γ s.v r cv)

theorem Split.standard_level
    (b : GL (Fin 2) ℚ_[t]) (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g →
      s.factor.incl ((MulAut.conj b).symm g) ∈ U) :
    ∃ (V : OpenSubgroup L.H) (a : L.H), IsCompact (V : Set L.H) ∧
      (∀ g, integralGL (PadicInt.subring t) g → s.factor.incl g ∈ V) ∧
      Transport U.toSubgroup V.toSubgroup a ∧ ∀ v, v ≠ s.v → (L.factor v).proj a = 1 := by
  let a := s.factor.incl b⁻¹
  let V : OpenSubgroup L.H := OpenSubgroup.comap (MulAut.conj a).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) U
  have cv : IsCompact (V : Set L.H) :=
    ((Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)).isCompact_preimage.mpr cp
  have mem (g : GL (Fin 2) ℚ_[t]) (hg : integralGL (PadicInt.subring t) g) :
      s.factor.incl g ∈ V := by
    change a * s.factor.incl g * a⁻¹ ∈ U
    simpa only [a, MulAut.conj_symm_apply,map_mul,map_inv,inv_inv] using full g hg
  have h : Transport U.toSubgroup V.toSubgroup a := by
    intro x
    change x ∈ U ↔ a * (a⁻¹*x*a) * a⁻¹ ∈ U
    simp [mul_assoc]
  have away (v : Pl) (hv : v ≠ s.v) : (L.factor v).proj a = 1 :=
    L.disjoint hv (s.chart b⁻¹)
  exact ⟨V,a,cv,mem,h,away⟩

theorem Split.adjust_forms (H : s.Spherical k R Γ r) (ne : r.v ≠ s.v)
    (b : GL (Fin 2) ℚ_[t]) (U : OpenSubgroup L.H) (cp : IsCompact (U : Set L.H))
    (full : ∀ g, integralGL (PadicInt.subring t) g →
      s.factor.incl ((MulAut.conj b).symm g) ∈ U) :
    Nonempty (Eigenforms k N R Γ s.v r cp) := by
  obtain ⟨V,a,cv,mem,h,away⟩ := s.standard_level b U cp full
  obtain ⟨E⟩ := H V cv mem
  exact ⟨E.transport h away ne cp⟩

end
end ACSP.LocalGroups

