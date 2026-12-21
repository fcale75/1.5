import ACSP.SpSimple
import ACSP.Away

/-!
# Transport to a split direct factor

The point reflection is tested on its local projection. Conjugation
by an adelic element on this factor is conjugation by the projection.
The torus test uses the image of a diagonal Levi element.
-/
namespace ACSP.Detection.Factor
open Sp Matrix Filter Topology
open scoped Matrix

variable {G L : Type*} [Group G] [Group L] (D : Factor L G)

theorem injective : Function.Injective D.incl :=
  Function.LeftInverse.injective D.left

def image (x : L) : D.incl.range := D.incl.rangeRestrict x

theorem center_iff (x : L) : D.image x ∈ Subgroup.center D.incl.range ↔ x ∈ Subgroup.center L := by
  rw [Subgroup.mem_center_iff,Subgroup.mem_center_iff]
  constructor
  · exact fun h y => D.injective (by rw [map_mul,map_mul]; exact congrArg Subtype.val (h (D.image y)))
  · rintro h ⟨_,y,rfl⟩
    apply Subtype.ext
    exact (map_mul D.incl y x).symm.trans ((congrArg D.incl (h y)).trans (map_mul D.incl x y))

theorem conjugates (g : G) (w : D.incl.range) :
    g * w.val = (D.image (D.proj g) * w * (D.image (D.proj g))⁻¹).val * g := by
  obtain ⟨_,x,rfl⟩ := w
  let a := D.incl (D.proj g)
  have e : D.proj (a⁻¹*g) = 1 := by unfold a; rw [map_mul,map_inv,D.left,inv_mul_cancel]
  have cm := (D.apart x _ e).eq
  change g * D.incl x = a * D.incl x * a⁻¹ * g
  rw [mul_assoc _ a⁻¹ g,mul_assoc a,cm,← mul_assoc,mul_inv_cancel_left]

theorem simple [IsSimpleGroup (L ⧸ Subgroup.center L)] :
    IsSimpleGroup (D.incl.range ⧸ Subgroup.center D.incl.range) := by
  let e := MulEquiv.ofBijective D.incl.rangeRestrict
    ⟨fun _ _ h => D.injective (congrArg Subtype.val h),D.incl.rangeRestrict_surjective⟩
  exact (QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq e.symm)).isSimpleGroup

variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]
    [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace G]

theorem split_torus (v : Factor (GroupSp I P) G) (ct : Continuous v.incl)
    {A : GL I P} {a : I → P} (diag : A.val = diagonal a)
    (powers : ∀ i, a i = 1 ∨ Tendsto (fun n : ℕ => a i ^ n) atTop (𝓝 0))
    (active : ∃ i, a i ≠ 1) :
    Subgroup.closure (contracted (v.image (levi A))) = ⊤ :=
  map_contracted v.incl.rangeRestrict (ct.subtype_mk _) v.incl.rangeRestrict_surjective
    (diagonal_contraction diag powers active)

end ACSP.Detection.Factor
