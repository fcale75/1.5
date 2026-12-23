import ACSP.HurwitzIntegralLifts

/-! # The matrix level and the level in the presentation are isomorphic -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

namespace LinearLift
open CentralRestriction
variable (L : LinearLift R C)

def joint := (cubic.comp L.q).prod L.r

abbrev level := L.joint.ker

theorem joint_onto : Function.Surjective L.joint := by
  rintro ⟨c,t⟩
  obtain ⟨w,hw⟩ := R.onto (c,C.π t)
  obtain ⟨x,hx,ht⟩ := L.onto w t (congrArg Prod.snd hw)
  refine ⟨x,Prod.ext ?_ ht⟩
  change cubic (L.q x) = c
  rw [hx]
  exact congrArg Prod.fst hw

theorem mem (x : Linear) : x ∈ L.level ↔ cubic (L.q x) = 1 ∧ L.r x = 1 :=
  MonoidHom.mem_ker.trans Prod.ext_iff

def toLevel : L.level →* N :=
  (L.q.comp L.level.subtype).codRestrict N (by
    intro x
    obtain ⟨hc,hr⟩ := (L.mem _).mp x.property
    apply (R.mem _).mpr
    exact ⟨hc,by change R.p (L.q x.val) = 1; rw [L.comm,hr,map_one]⟩)

theorem bijective : Function.Bijective L.toLevel := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply L.faithful
    · rw [map_mul,map_inv,mul_inv_eq_one]
      exact congrArg Subtype.val h
    rw [map_mul,map_inv,((L.mem _).mp x.property).2,((L.mem _).mp y.property).2,
      inv_one,mul_one]
  intro w
  obtain ⟨hc,hp⟩ := (R.mem _).mp w.property
  obtain ⟨x,hx,hr⟩ := L.onto w.val 1 (hp.trans (map_one _).symm)
  exact ⟨⟨x,(L.mem _).mpr ⟨by rw [hx,hc],hr⟩⟩,Subtype.ext hx⟩

def levelEquiv : L.level ≃* N := MulEquiv.ofBijective L.toLevel L.bijective

theorem conjugation [N.Normal] (x : Linear) (n : L.level) :
    L.toLevel (conjugate L.level x n) = conjugate N (L.q x) (L.toLevel n) := by
  apply Subtype.ext
  change L.q (x*n.val*x⁻¹) = L.q x * L.q n.val * (L.q x)⁻¹
  rw [map_mul,map_mul,map_inv]

end LinearLift

end
end ACSP.Hurwitz.Arithmetic
