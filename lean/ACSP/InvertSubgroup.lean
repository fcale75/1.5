import ACSP.ChangeInvertedLevel
import ACSP.StrongApproximation
import ACSP.ReplaceFactor

/-!
# Inverting a prime in a rational subgroup

The congruence theorem can be stated using the original matrix entries.
To use it in the closure of a rational subgroup we only need to know
that the v-component of each rational point belongs to the closure.
Strong approximation supplies that fact.
-/
namespace ACSP.Arithmetic
open Topology Detection
noncomputable section
variable {ι R : Type} [Group R] {M : LocalGroups ι} {ρ : R →* M.H}
    {S : Subgroup R} {v : ι}

theorem InvertedAt.subgroup (h : InvertedAt (ρ.comp S.subtype) v)
    (part : ∀ g : S, (M.factor v).incl ((M.factor v).proj (ρ g.val)) ∈ adelic ρ S)
    (V : OpenSubgroup M.H) :
    InvertedCSP (diagonal ρ S) ((M.factor v).incl.range.comap (adelic ρ S).subtype)
      (sublevel ρ S V) := by
  let p := M.factor v
  let H := p.incl.range
  have : H.Normal := p.normal
  let T := adelic ρ S
  let L := H.comap T.subtype
  have : L.Normal := (show H.Normal from p.normal).comap _
  let f := ρ.comp S.subtype
  let W := OpenSubgroup.comap p.outside
    (continuous_id.mul ((M.inclusion v).comp (M.projection v)).inv) V
  have sub : H ≤ W.toSubgroup := by
    rintro _ ⟨a,rfl⟩
    change p.outside (p.incl a) ∈ V
    rw [p.outside_incl]
    exact V.one_mem
  let A := (W.toSubgroup ⊔ H).comap f
  let B := ((sublevel ρ S V).toSubgroup ⊔ L).comap (diagonal ρ S)
  have le : A ≤ B := by
    intro g hg
    have out : p.outside (ρ g.val) ∈ V := (sup_le le_rfl sub) (show f g ∈ W.toSubgroup ⊔ H from hg)
    let z : T := ⟨_,part g⟩
    have hz : z ∈ L := ⟨_,rfl⟩
    exact Subgroup.mem_sup_of_normal_right.mpr
      ⟨diagonal ρ S g * z⁻¹,out,z,hz,inv_mul_cancel_right _ _⟩
  intro K fin
  have idx : (K.comap (Subgroup.inclusion le)).FiniteIndex := inferInstance
  obtain ⟨U,hu⟩ := h.level W _ idx
  refine ⟨sublevel ρ S (U ⊓ W),fun g hg => ?_⟩
  have mem : f g.val ∈ (U ⊓ W).toSubgroup ⊔ H := by
    obtain ⟨a,ha,b,hb,e⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show diagonal ρ S g.val ∈ (sublevel ρ S (U ⊓ W)).toSubgroup ⊔ L from hg)
    exact Subgroup.mem_sup_of_normal_right.mpr ⟨a.val,ha,b.val,hb,congrArg Subtype.val e⟩
  rw [OpenSubgroup.toSubgroup_inf] at mem
  have ga : g.val ∈ A := sup_le_sup_right (α := Subgroup M.H) inf_le_right H mem
  exact hu ⟨g.val,ga⟩ (sup_le_sup_right (α := Subgroup M.H) inf_le_left H mem)

end
end ACSP.Arithmetic
