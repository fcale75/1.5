import ACSP.HurwitzBoxFactor

/-! # Coordinates adapted to a prescribed isomorphism at one prime -/
namespace ACSP.LocalGroups.Box
open Detection Topology
noncomputable section
variable {ι : Type} {L : LocalGroups ι} (S : Box L) (v : ι)
variable {C : Type} [Group C] [TopologicalSpace C] (e : C ≃ₜ* (S.U v).toSubgroup)

def pair : S.level.toSubgroup ≃ₜ* C × S.rest v :=
  let d := (S.localFactor v).coordinates (S.local_inc v) (S.local_pr v)
  let f := (d.trans (Homeomorph.prodComm _ _)).trans
    (Homeomorph.prodCongr e.symm.toHomeomorph (Homeomorph.refl _))
  { toEquiv := f.toEquiv
    map_mul' := fun x y => Prod.ext
      (map_mul (e.symm.toMulEquiv.toMonoidHom.comp (S.localFactor v).proj) x y)
      (map_mul (S.localFactor v).remainder x y)
    continuous_toFun := f.continuous
    continuous_invFun := f.symm.continuous }

theorem pair_first (x : S.level.toSubgroup) : (e (S.pair v e x).1).val = x.val v :=
  congrArg Subtype.val (e.apply_symm_apply ((S.localFactor v).proj x))

theorem pair_rest (x : S.level.toSubgroup) {w : ι} (ne : w ≠ v) :
    (S.pair v e x).2.val.val w = x.val w := S.rest_coordinate v x ne

theorem pair_pure (x : S.level.toSubgroup) (g : C) (h : S.pair v e x = (g,1)) :
    x.val = (L.factor v).incl (e g).val := by
  have a : (S.localFactor v).remainder x = 1 := congrArg Prod.snd h
  have b : (S.localFactor v).proj x = e g :=
    (e.apply_symm_apply _).symm.trans (congrArg e (congrArg Prod.fst h))
  have t := (S.localFactor v).remainder_mul x
  rw [a,Subgroup.coe_one,one_mul,b] at t
  exact congrArg Subtype.val t.symm

end
end ACSP.LocalGroups.Box
