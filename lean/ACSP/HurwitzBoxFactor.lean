import ACSP.AdelicBox
import ACSP.SeparateFactor

/-! # Splitting one coordinate off a compact open product -/
namespace ACSP.LocalGroups.Box
open Detection Topology
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (S : Box L) (v : ι)

theorem single_mem (g : (S.U v).toSubgroup) : (L.factor v).incl g.val ∈ S.level := by
  intro w
  change (L.factor w).proj ((L.factor v).incl g.val) ∈ S.U w
  by_cases h : w = v
  · subst w
    rw [(L.factor v).left]
    exact g.property
  rw [L.disjoint h]
  exact (S.U w).one_mem

def localFactor : Factor (S.U v).toSubgroup S.level.toSubgroup where
  incl := ((L.factor v).incl.comp (S.U v).toSubgroup.subtype).codRestrict
    S.level.toSubgroup (S.single_mem v)
  proj := ((L.factor v).proj.comp S.level.toSubgroup.subtype).codRestrict
    (S.U v).toSubgroup (fun x => x.property v)
  left g := Subtype.ext ((L.factor v).left g.val)
  apart g x h := Subtype.ext ((L.factor v).apart g.val x.val (congrArg Subtype.val h)).eq

theorem local_inc : Continuous (S.localFactor v).incl :=
  ((L.inclusion v).comp continuous_subtype_val).subtype_mk _

theorem local_pr : Continuous (S.localFactor v).proj :=
  ((L.projection v).comp continuous_subtype_val).subtype_mk _

abbrev rest := (S.localFactor v).proj.ker

theorem rest_coordinate (x : S.level.toSubgroup) {w : ι} (ne : w ≠ v) :
    ((S.localFactor v).remainder x).val.val w = x.val w := by
  change (L.factor w).proj (x.val * ((L.factor v).incl (x.val v))⁻¹) = _
  rw [map_mul,map_inv,L.disjoint ne,inv_one,mul_one]
  rfl

end
end ACSP.LocalGroups.Box
