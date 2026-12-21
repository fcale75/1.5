import ACSP.OddProjectionKernel

/-! # Identifying the geometric points of the kernel with the image of the idempotent -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "Z" => equalizer p (1 : X ⟶ Y)


variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

def liftPoint (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1) (x : e.range) : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z :=
  equalizer.lift (u (.ofAdd x.val)) ((kill x).trans (comp_one _).symm)

omit [IsMonHom p] in
theorem liftPoint_inc (x : e.range) :
    liftPoint p u e kill x ≫ inclusion p = u (.ofAdd x.val) :=
  equalizer.lift_ι _ _

include proj in
omit [IsMonHom p] in
theorem points_bijective : Function.Bijective (liftPoint p u e kill) := by
  constructor
  · intro x y h
    have t := congrArg (fun a => a ≫ inclusion p) h
    rw [liftPoint_inc,liftPoint_inc] at t
    exact Subtype.ext (congrArg Multiplicative.toAdd (u.injective t))
  intro b
  obtain ⟨z,hz⟩ := u.surjective (b ≫ inclusion p)
  have h := proj z.toAdd
  change u z ≫ p ≫ i = u (.ofAdd (z.toAdd - e z.toAdd)) at h
  rw [hz,Category.assoc,← Category.assoc (inclusion p),inclusion_p,one_comp,comp_one] at h
  have eq : z.toAdd - e z.toAdd = 0 :=
    congrArg Multiplicative.toAdd (u.injective (h.symm.trans (map_one u).symm))
  refine ⟨⟨z.toAdd,z.toAdd,(sub_eq_zero.mp eq).symm⟩,?_⟩
  apply (cancel_mono (inclusion p)).mp
  rw [liftPoint_inc]
  exact hz

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
