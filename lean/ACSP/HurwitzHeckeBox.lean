import ACSP.HurwitzHeckeAway
import ACSP.HurwitzBoxFactor

/-! A double coset supported at one place has the local degree.
Its representatives and conjugation are unchanged at the other places. -/
namespace ACSP.LocalGroups.Box
open ACSP.Hurwitz.Hecke
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (B : Box L) (q : ι) (a : L.G q)
set_option maxHeartbeats 2200000

theorem single_overlap :
    (overlap B.level ((L.factor q).incl a)).toSubgroup =
    (overlap (B.U q) a).toSubgroup.comap (B.localFactor q).proj := by
  ext x
  change (∀ w, (L.factor w).proj ((L.factor q).incl a * x.val *
    ((L.factor q).incl a)⁻¹) ∈ B.U w) ↔ a * (L.factor q).proj x.val * a⁻¹ ∈ B.U q
  constructor
  · intro h
    simpa only [map_mul,map_inv,(L.factor q).left] using h q
  intro h w
  rw [map_mul,map_mul,map_inv]
  by_cases he : w = q
  · subst w
    rw [(L.factor q).left]
    exact h
  rw [L.disjoint he,inv_one,one_mul,mul_one]
  exact x.property w

theorem single_degree :
    (overlap B.level ((L.factor q).incl a)).toSubgroup.index =
      (overlap (B.U q) a).toSubgroup.index := by
  rw [B.single_overlap,Subgroup.index_comap_of_surjective _ (Function.RightInverse.surjective
    (B.localFactor q).left)]

theorem single_away {i j : ι} (hi : i ≠ q) (hj : j ≠ q)
    (Q : OpenSubgroup B.level.toSubgroup)
    (sub : ∀ x, (B.localFactor i).proj x = 1 → (B.localFactor j).proj x = 1 → x ∈ Q) :
    Away Q ((L.factor q).incl a) := by
  constructor
  · intro v
    let w := (B.localFactor q).incl ((B.localFactor q).proj v)
    have other (r : ι) (ne : r ≠ q) : (B.localFactor r).proj w = 1 :=
      Subtype.ext (L.disjoint ne _)
    refine ⟨w,sub w (other i hi) (other j hj),?_⟩
    change w⁻¹*v ∈ (overlap B.level _).toSubgroup
    rw [B.single_overlap,Subgroup.mem_comap,map_mul,map_inv,
      show (B.localFactor q).proj w = _ from (B.localFactor q).left _,inv_mul_cancel]
    exact Subgroup.one_mem _
  · intro x hx
    let y : B.level.toSubgroup := ⟨_,hx⟩
    have other (r : ι) (ne : r ≠ q) : (B.localFactor r).proj (y*x⁻¹) = 1 := by
      rw [map_mul,map_inv,mul_inv_eq_one]
      apply Subtype.ext
      change (L.factor r).proj ((L.factor q).incl a * x.val *
        ((L.factor q).incl a)⁻¹) = (L.factor r).proj x.val
      rw [map_mul,map_mul,map_inv,L.disjoint ne,inv_one,one_mul,mul_one]
    exact ⟨y,rfl,sub _ (other i hi) (other j hj)⟩

end
end ACSP.LocalGroups.Box
