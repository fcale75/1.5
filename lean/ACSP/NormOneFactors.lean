import ACSP.AdelicAxis
import ACSP.AdelicFactor
import ACSP.CompactGenerationSL

/-! # Split direct factors of the adelic norm-one group -/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace Norms
variable (N : Norms (F := F) L) (v : HeightOneSpectrum (𝓞 F))

def part : Factor (N.n v).ker N.ν.ker where
  incl := N.single (N.n v).ker.subtype (fun a => a.property)
  proj := N.coordinate v
  left x := Subtype.ext ((L.factor v).left x.val)
  apart x y h := by
    apply Subtype.ext
    exact ((L.factor v).apart x.val y.val (congrArg Subtype.val h)).eq

theorem part_continuous : Continuous (N.part v).incl :=
  N.continuous_single (N.n v).ker.subtype (fun a => a.property) continuous_subtype_val

theorem part_disjoint {w : Pl} (ne : v ≠ w) (x : (N.n w).ker) :
    N.coordinate v ((N.part w).incl x) = 1 := Subtype.ext (L.disjoint ne x.val)

end Norms

namespace Split
variable {K : Type} [NontriviallyNormedField K] (s : Split N K)

def inSL (g : SL K) : (N.n s.v).ker := by
  refine ⟨s.chart (SpecialLinearGroup.toGL g),?_⟩
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [s.det]
  change s.field g.val.det = 1
  rw [g.property,map_one]

def outSL (u : (N.n s.v).ker) : SL K := by
  refine ⟨(s.chart.symm u.val).val,?_⟩
  apply s.field.injective
  rw [← s.det,ContinuousMulEquiv.apply_symm_apply,MonoidHom.mem_ker.mp u.property,
    map_one,Units.val_one]

def special : SL K ≃ₜ* (N.n s.v).ker where
  toFun := s.inSL
  invFun := s.outSL
  left_inv g := Subtype.ext
    (congrArg Units.val (s.chart.symm_apply_apply (SpecialLinearGroup.toGL g)))
  right_inv u := Subtype.ext (by
    refine Eq.trans ?_ (s.chart.apply_symm_apply u.val)
    exact congrArg s.chart (Units.ext rfl))
  map_mul' g h := Subtype.ext (by
    change s.chart (SpecialLinearGroup.toGL (g*h)) =
      s.chart (SpecialLinearGroup.toGL g) * s.chart (SpecialLinearGroup.toGL h)
    rw [map_mul,map_mul])
  continuous_toFun := (s.chart.continuous.comp SpecialLinearGroup.continuous_toGL).subtype_mk _
  continuous_invFun :=
    (Units.continuous_val.comp (s.chart.symm.continuous.comp continuous_subtype_val)).subtype_mk _

def specialFactor (s : Split N K) : Factor (SL K) N.ν.ker where
  incl := (N.part s.v).incl.comp s.special.toMulEquiv.toMonoidHom
  proj := s.special.symm.toMulEquiv.toMonoidHom.comp (N.coordinate s.v)
  left x := by
    change s.special.symm ((N.part s.v).proj ((N.part s.v).incl (s.special x))) = x
    rw [(N.part s.v).left,ContinuousMulEquiv.symm_apply_apply]
  apart x y h := (N.part s.v).apart (s.special x) y
    ((map_eq_one_iff _ s.special.symm.injective).mp h)

theorem special_incl : Continuous s.specialFactor.incl :=
  (N.part_continuous s.v).comp s.special.continuous

theorem special_proj : Continuous s.specialFactor.proj :=
  s.special.symm.continuous.comp (N.continuous_coordinate s.v)

end Split
end
end ACSP.LocalGroups
