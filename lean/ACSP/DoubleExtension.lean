import ACSP.MetaplecticCocycles

/-!
# The two-fold extension attached to a class killed by two

If 2b is the coboundary of u, use the pairs (x,z) with 2z = u(x).
Our convention is that a splitting t satisfies δt = b. This accounts
for the minus sign in the product.
-/
namespace ACSP.Kernel
open Topology
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] {ρ : R →* G}

structure Twice (b : splitCocycles ρ) where
  u : G → Circle
  ct : Continuous u
  eq : ∀ x y, b.val (x,y) + b.val (x,y) = u x + u y - u (x*y)

variable {b : splitCocycles ρ} (D : Twice b)

theorem Twice.one : D.u 1 = 0 := by
  simpa only [b.property.2.1,one_mul,zero_add,add_sub_cancel_right] using (D.eq 1 1).symm

structure DoubleExtension where
  base : G
  coord : Circle
  eq : coord + coord = D.u base

namespace DoubleExtension
variable {D}

@[ext] theorem ext {x y : DoubleExtension D}
    (h : x.base = y.base) (e : x.coord = y.coord) : x = y := by
  cases x
  cases y
  congr

instance : One (DoubleExtension D) := ⟨⟨1,0,by simp [D.one]⟩⟩

instance : Mul (DoubleExtension D) where
  mul x y := ⟨x.base*y.base,x.coord + y.coord - b.val (x.base,y.base),by
    rw [sub_add_sub_comm,D.eq,add_add_add_comm,x.eq,y.eq,sub_sub_cancel]⟩

instance : Inv (DoubleExtension D) where
  inv x := ⟨x.base⁻¹,b.val (x.base⁻¹,x.base) - x.coord,by
    rw [sub_add_sub_comm,D.eq,x.eq,inv_mul_cancel,D.one,sub_zero,add_sub_cancel_right]⟩

instance : Group (DoubleExtension D) where
  mul_assoc x y z := by
    apply ext (mul_assoc x.base y.base z.base)
    change x.coord + y.coord - b.val (x.base,y.base) + z.coord -
      b.val (x.base*y.base,z.base) = x.coord + (y.coord + z.coord - b.val (y.base,z.base)) -
      b.val (x.base,y.base*z.base)
    rw [sub_add_eq_add_sub,sub_sub,b.property.2.2.2.1,add_assoc,← add_sub_assoc,sub_sub]
  one_mul x := by
    apply ext (one_mul x.base)
    change 0 + x.coord - b.val (1,x.base) = x.coord
    rw [b.property.2.1,zero_add,sub_zero]
  mul_one x := by
    apply ext (mul_one x.base)
    change x.coord + 0 - b.val (x.base,1) = x.coord
    rw [b.property.2.2.1,add_zero,sub_zero]
  inv_mul_cancel x := by
    apply ext (inv_mul_cancel x.base)
    change b.val (x.base⁻¹,x.base) - x.coord + x.coord - b.val (x.base⁻¹,x.base) = 0
    rw [sub_add_cancel,sub_self]

def proj : DoubleExtension D →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coord_mul (x y : DoubleExtension D) :
    (x*y).coord = x.coord + y.coord - b.val (x.base,y.base) := rfl

def pair (x : DoubleExtension D) := (x.base,x.coord)

instance : TopologicalSpace (DoubleExtension D) := TopologicalSpace.induced pair inferInstance

theorem closed : IsClosedEmbedding (pair (D := D)) := by
  refine ⟨.induced (fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h)),?_⟩
  have e : Set.range (pair (D := D)) = {p : G × Circle | p.2 + p.2 = D.u p.1} := by
    ext p
    exact ⟨by rintro ⟨x,rfl⟩; exact x.eq,fun h => ⟨⟨p.1,p.2,h⟩,rfl⟩⟩
  rw [e]
  exact isClosed_eq (continuous_snd.add continuous_snd) (D.ct.comp continuous_fst)

instance [T2Space G] : T2Space (DoubleExtension D) := closed.isEmbedding.t2Space

theorem base_ct : Continuous (base (D := D)) := continuous_fst.comp closed.continuous
theorem coord_ct : Continuous (coord (D := D)) := continuous_snd.comp closed.continuous

instance [IsTopologicalGroup G] : IsTopologicalGroup (DoubleExtension D) where
  continuous_mul := by
    apply closed.isEmbedding.continuous_iff.mpr
    exact ((base_ct.comp continuous_fst).mul (base_ct.comp continuous_snd)).prodMk
      (((coord_ct.comp continuous_fst).add (coord_ct.comp continuous_snd)).sub
        (b.property.1.comp ((base_ct.comp continuous_fst).prodMk (base_ct.comp continuous_snd))))
  continuous_inv := by
    apply closed.isEmbedding.continuous_iff.mpr
    exact base_ct.inv.prodMk ((b.property.1.comp (base_ct.inv.prodMk base_ct)).sub coord_ct)

theorem compact_over {S : Set G} (cp : IsCompact S) :
    IsCompact ((proj (D := D)) ⁻¹' S) := by
  have e : proj (D := D) ⁻¹' S = pair ⁻¹' (S ×ˢ (Set.univ : Set Circle)) := by
    ext x
    exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  rw [e]
  exact closed.isCompact_preimage (cp.prod isCompact_univ)

instance [TotallyDisconnectedSpace G] : TotallyDisconnectedSpace (DoubleExtension D) := by
  rw [totallyDisconnectedSpace_iff]
  intro S _ hS x hx y hy
  have same (z : DoubleExtension D) (hz : z ∈ S) : z.base = x.base :=
    (hS.image base base_ct.continuousOn).subsingleton ⟨z,hz,rfl⟩ ⟨x,hx,rfl⟩
  let t := fun z : S => z.val.coord - x.coord
  have ct : Continuous t := (coord_ct.comp continuous_subtype_val).sub continuous_const
  have h : IsLocallyConstant t := by
    apply locally_constant_sign ct
    intro z
    unfold t
    rw [sub_add_sub_comm,z.val.eq,x.eq,same z.val z.property,sub_self]
  have := isPreconnected_iff_preconnectedSpace.mp hS
  exact ext (same y hy).symm (sub_left_inj.mp
    (h.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩))

end DoubleExtension
end
end ACSP.Kernel
