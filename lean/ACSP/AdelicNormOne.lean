import ACSP.AdelicPoints

/-! # Rational points in the norm-one adeles -/
namespace ACSP.LocalGroups
open Filter Topology NumberField IsDedekindDomain FiniteIdeles Hermitian
open scoped NumberField.AdeleRing
noncomputable section
variable {F D T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    [Group T] [TopologicalSpace T]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace Norms
variable (E : T ≃ₜ* N.ν.ker)

def inclusion (E : T ≃ₜ* N.ν.ker) : T →* L.H :=
  N.ν.ker.subtype.comp E.toMulEquiv.toMonoidHom

theorem embedding : IsEmbedding (inclusion E) :=
  IsEmbedding.subtypeVal.comp E.toHomeomorph.isEmbedding

theorem range : (inclusion E).range = N.ν.ker := by
  ext x
  exact ⟨by rintro ⟨t,rfl⟩; exact (E t).property, fun h =>
    ⟨E.symm ⟨x,h⟩,congrArg Subtype.val (E.apply_symm_apply ⟨x,h⟩)⟩⟩

end Norms

namespace Points
variable (P : Points B N)

omit [NumberField F] in
theorem unitary_norm (u : unitary D) : B.normUnits (Unitary.toUnits u) = 1 := by
  apply Units.ext
  change B.nrd u.val = 1
  apply (algebraMap F D).injective
  rw [B.nrd_scalar,map_one]
  exact (Unitary.mem_iff.mp u.property).2

def normOne : unitary D →* N.ν.ker :=
  (P.diagonal.comp Unitary.toUnits).codRestrict N.ν.ker fun u => by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,P.rational_norm,unitary_norm,map_one]

theorem of_norm_one (v : Pl) {x : Dˣ} (h : P.diagonal x ∈ N.ν.ker) :
    ∃ u : unitary D, Unitary.toUnits u = x := by
  rw [MonoidHom.mem_ker,P.rational_norm] at h
  have one : algebraMap F (v.adicCompletion F) (B.nrd x.val) = 1 :=
    congrArg (fun y : 𝔸ᶠ[F]ˣ => y.val v) h
  have eq : B.nrd x.val = 1 := (algebraMap F (v.adicCompletion F)).injective
    (one.trans (map_one _).symm)
  have st : x.val * star x.val = 1 := by rw [← B.nrd_scalar,eq,map_one]
  exact ⟨⟨x.val,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp st,st⟩⟩,Units.ext rfl⟩

variable (E : T ≃ₜ* N.ν.ker)

def rational : unitary D →* T := E.symm.toMulEquiv.toMonoidHom.comp P.normOne

theorem rational_apply (u : unitary D) :
    Norms.inclusion E (P.rational E u) = P.diagonal (Unitary.toUnits u) :=
  congrArg Subtype.val (E.apply_symm_apply (P.normOne u))

theorem rational_range (v : Pl) :
    (P.rational E).range = P.diagonal.range.comap (Norms.inclusion E) := by
  ext t
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(P.rational_apply E u).symm⟩
  rintro ⟨x,hx⟩
  have h : P.diagonal x ∈ N.ν.ker := hx.symm ▸ (show Norms.inclusion E t ∈ N.ν.ker from (E t).property)
  obtain ⟨u,rfl⟩ := P.of_norm_one v h
  exact ⟨u,(Norms.embedding E).injective ((P.rational_apply E u).trans hx)⟩

end Points
end
end ACSP.LocalGroups
