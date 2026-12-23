import ACSP.HurwitzEvenTables

/-!
# Pull back the linear symplectic group to the presentation

The two factors of the reduction lift to a surjective map from
this group onto the cubic group times the linear symplectic group.
The kernel maps onto the original level.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words CentralRestriction groupCohomology
variable {N : Subgroup H} [N.Normal] (R : Reduction N G) (C : CentralQuotient F G)

def linearCover : Subgroup (H × J₃) where
  carrier := {x | R.p x.1 = C.π x.2}
  one_mem' := (map_one R.p).trans (map_one C.π).symm
  mul_mem' := by
    intro x y hx hy
    change R.p (x.1 * y.1) = C.π (x.2 * y.2)
    rw [map_mul,map_mul,show R.p x.1 = C.π x.2 from hx,show R.p y.1 = C.π y.2 from hy]
  inv_mem' := by
    intro x hx
    change R.p x.1⁻¹ = C.π x.2⁻¹
    rw [map_inv,map_inv,show R.p x.1 = C.π x.2 from hx]

def forget : linearCover R C →* H :=
  (MonoidHom.fst _ _).comp (linearCover R C).subtype

def linearPart : linearCover R C →* J₃ :=
  (MonoidHom.snd _ _).comp (linearCover R C).subtype

def linearReduction := (cubic.comp (forget R C)).prod (linearPart R C)

omit [N.Normal] in
theorem forget_onto : Function.Surjective (forget R C) := by
  intro h
  obtain ⟨a,e⟩ := C.onto (R.p h)
  exact ⟨⟨(h,a),e.symm⟩,rfl⟩

omit [N.Normal] in
theorem cover_onto : Function.Surjective (linearReduction R C) := by
  rintro ⟨c,g⟩
  obtain ⟨h,e⟩ := R.onto (c,C.π g)
  exact ⟨⟨(h,g),congrArg Prod.snd e⟩,Prod.ext (show cubic h = c from congrArg Prod.fst e) rfl⟩

omit [N.Normal] in
theorem cover_level : (linearReduction R C).ker.map (forget R C) = N := by
  ext h
  rw [R.mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have e := MonoidHom.mem_ker.mp hx
    have p : linearPart R C x = 1 := congrArg Prod.snd e
    have a : R.p (forget R C x) = C.π (linearPart R C x) := x.property
    exact ⟨congrArg Prod.fst e,by rw [a,p,map_one]⟩
  rintro ⟨hc,hp⟩
  exact ⟨⟨(h,1),hp.trans (map_one C.π).symm⟩,MonoidHom.mem_ker.mpr (Prod.ext hc rfl),rfl⟩


end
end ACSP.Hurwitz.FiniteModel
