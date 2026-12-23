import ACSP.HurwitzCubicKernel

/-! # Passing from the presentation to arithmetic first cohomology -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
open Module groupCohomology FiniteModel LevelSpace
variable {G : Type} [Group G]

def binaryRank (U : Type) [Group U] :=
  finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) U (ZMod 2)))

theorem binaryRank_equiv {U V : Type} [Group U] [Group V] (e : U ≃* V) :
    binaryRank U = binaryRank V := by
  let f := MulEquiv.toAdditive e
  let g : (Additive U →+ ZMod 2) ≃ₗ[ZMod 2] (Additive V →+ ZMod 2) :=
    { toFun := fun a => a.comp f.symm.toAddMonoidHom
      invFun := fun a => a.comp f.toAddMonoidHom
      left_inv := by intro a; ext x; simp
      right_inv := by intro a; ext x; simp
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  exact (H1IsoOfIsTrivial (Rep.trivial (ZMod 2) U (ZMod 2))).toLinearEquiv.finrank_eq.trans
    (g.finrank_eq.trans
      (H1IsoOfIsTrivial (Rep.trivial (ZMod 2) V (ZMod 2))).toLinearEquiv.finrank_eq.symm)

theorem rank_preimage (cover : HoroballCover) (L : Subgroup Projective) :
    binaryRank L = binaryRank (L.comap wordMap) := by
  symm
  apply binaryRank_equiv
  apply MulEquiv.ofBijective (wordMap.subgroupComap L)
  constructor
  · intro x y h
    exact Subtype.ext ((word_bijective cover).1 (congrArg Subtype.val h))
  intro y
  obtain ⟨w,hw⟩ := word_surjective y.val
  exact ⟨⟨w,show wordMap w ∈ L from hw.symm ▸ y.property⟩,Subtype.ext hw⟩

theorem rank_actual (cover : HoroballCover) (red : Projective →* G) :
    binaryRank (actualLevel z root red) = binaryRank (cubic.prod (red.comp wordMap)).ker := by
  rw [rank_preimage cover,level_preimage]

end
end ACSP.Hurwitz.Arithmetic
