import ACSP.OppositePoints
import ACSP.EvaluationAction

/-!
# Restriction determines a lift uniquely

For a map of evaluation sequences inducing the identity on k, the
square formed by the middle and right terms is Cartesian. An ordinary
class and a lift of its restriction determine a unique lift upstairs.
-/
namespace ACSP.Inversion.Pull
noncomputable section
variable {k M Z A B : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {D : Evaluation k M Z} {E : Evaluation k A B}
    {s : M →ₗ[k] M} {t : A →ₗ[k] A} (f : Pull D E s t)

open Action

include f in
theorem ext_middle {u v : M} (h : D.π u = D.π v) (e : f.middle u = f.middle v) :
    u = v := by
  have mem : u - v ∈ D.π.ker := by rw [LinearMap.mem_ker,map_sub,h,sub_self]
  rw [D.exact] at mem
  obtain ⟨a,ha⟩ := mem
  have z := f.base a
  rw [ha,map_sub,e,sub_self] at z
  have az := E.inj (z.symm.trans (map_zero E.ι).symm)
  rw [az,map_zero] at ha
  exact sub_eq_zero.mp ha.symm

/-- The formula is linear on the ambient product. Only compatible
pairs have the prescribed restriction. -/
def glue : Z × A →ₗ[k] M :=
  let l := (lift D).comp (LinearMap.fst k Z A)
  l + D.ι.comp ((retract E).comp (LinearMap.snd k Z A - f.middle.comp l))

theorem glue_class (z : Z) (w : A) : D.π (f.glue (z,w)) = z := by
  change D.π (lift D z + D.ι _) = z
  rw [map_add,D.kill,add_zero,lifted]

theorem glue_restrict {z : Z} {w : A} (e : E.π w = f.classes z) :
    f.middle (f.glue (z,w)) = w := by
  have mem : w - f.middle (lift D z) ∈ E.π.ker := by
    rw [LinearMap.mem_ker,map_sub,f.over,lifted,e,sub_self]
  rw [E.exact] at mem
  obtain ⟨a,ha⟩ := mem
  change f.middle (lift D z + D.ι (retract E (w - f.middle (lift D z)))) = w
  rw [← ha,retracted,map_add,f.base,ha,add_sub_cancel]

theorem glue_unique {z : Z} {w : A} (e : E.π w = f.classes z) :
    ∃! u, D.π u = z ∧ f.middle u = w := by
  refine ⟨f.glue (z,w),⟨f.glue_class z w,f.glue_restrict e⟩,fun u h => ?_⟩
  exact f.ext_middle (h.1.trans (f.glue_class z w).symm) (h.2.trans (f.glue_restrict e).symm)

end
end ACSP.Inversion.Pull
