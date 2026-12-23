import ACSP.HurwitzThreeObstruction

/-!
# Duality between the two simple models

The dot product on the full spaces gives all linear forms on S.
The vector associated with such a form is the symmetrization of
any representative, because evaluation against the two point
masses adds the two values.
-/
namespace ACSP.Hurwitz.FixedLine
open Module
noncomputable section
variable {F k G : Type} [Field F] [Fintype F] [DecidableEq F] [Field k] [Group G]

def dot (u : Functions F k) : Dual k (S F k) where
  toFun v := ∑ x, u x * v.val x
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem dot_onto : Function.Surjective (dot (F := F) (k := k)) := by
  intro l
  obtain ⟨r,hr⟩ := LinearMap.dualMap_surjective_of_injective (S F k).subtype_injective l
  refine ⟨fun x => r (Pi.single x 1),LinearMap.ext fun v => ?_⟩
  have h : (∑ x, v.val x • (Pi.single x 1 : Functions F k)) = v.val := by
    funext x
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ x, r (Pi.single x 1) * v.val x) = l v
  rw [← hr,LinearMap.dualMap_apply,Submodule.subtype_apply]
  conv_rhs => rw [← h,map_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [map_smul,smul_eq_mul,mul_comm])

theorem dot_single (x : Space F) (v : S F k) :
    dot (Pi.single x 1 : Functions F k) v = v.val x := by
  change (∑ y, (Pi.single x 1 : Functions F k) y * v.val y) = _
  simp [Pi.single_apply]

variable [CharP k 2] (two : (2 : F) ≠ 0)

def pairVector (two : (2 : F) ≠ 0) (x : Space F) : S F k :=
  ⟨symmetrize F k (Pi.single x 1),by rw [← range_S two]; exact ⟨_,rfl⟩⟩

def pairMap (two : (2 : F) ≠ 0) : Dual k (S F k) →ₗ[k] Functions F k :=
  LinearMap.pi (fun x => Dual.eval k (S F k) (pairVector two x))

theorem pair_dot (u : Functions F k) :
    pairMap two (dot u) = symmetrize F k u := by
  funext x
  change (∑ y, u y * ((Pi.single x 1 : Functions F k) y +
    (Pi.single x 1 : Functions F k) (-y))) = u x + u (-x)
  simp [mul_add,Finset.sum_add_distrib,Pi.single_apply,neg_eq_iff_eq_neg]

theorem pair_range : (pairMap (k := k) two).range = S F k := by
  refine Eq.trans ?_ (range_S two)
  apply le_antisymm
  · rintro _ ⟨l,rfl⟩
    obtain ⟨u,rfl⟩ := dot_onto l
    exact ⟨u,(pair_dot two u).symm⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨dot u,pair_dot two u⟩

theorem pair_injective : Function.Injective (pairMap (k := k) two) := by
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have e := (pairMap (k := k) two).finrank_range_add_finrank_ker
  rw [pair_range,Subspace.dual_finrank_eq] at e
  omega

end
end ACSP.Hurwitz.FixedLine
