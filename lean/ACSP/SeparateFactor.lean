import ACSP.ReplaceFactor

/-!
# Separating the factors over one rational prime

For a continuous direct factor w the whole group is the product
of the kernel of its projection and the local group. Closed
embeddings on these two groups assemble to a closed embedding.
-/
namespace ACSP.Detection.Factor
open Topology
noncomputable section
variable {L A T H : Type} [Group L] [Group A] [Group T] [Group H] (w : Factor L A)

def remainder : A →* w.proj.ker :=
  w.outside.codRestrict w.proj.ker fun a => by
    change w.proj (a * (w.incl (w.proj a))⁻¹) = 1
    rw [map_mul,map_inv,w.left,mul_inv_cancel]

theorem remainder_incl (g : L) : w.remainder (w.incl g) = 1 :=
  Subtype.ext (w.outside_incl g)

theorem remainder_mul (a : A) : (w.remainder a).val * w.incl (w.proj a) = a :=
  inv_mul_cancel_right _ _

def combine (i : w.proj.ker →* T) (j : L →* H) : A →* T × H :=
  (i.comp w.remainder).prod (j.comp w.proj)

theorem combine_incl (i : w.proj.ker →* T) (j : L →* H) (x : L) :
    w.combine i j (w.incl x) = (1,j x) := by
  change (i (w.remainder (w.incl x)), j (w.proj (w.incl x))) = _
  rw [w.remainder_incl,w.left,map_one]

theorem combine_kernel {i : w.proj.ker →* T} {j : L →* H} (inj : Function.Injective i)
    (a : A) (h : (w.combine i j a).1 = 1) : a ∈ w.incl.range := by
  have e : w.remainder a = 1 := inj (h.trans (map_one i).symm)
  refine ⟨w.proj a,?_⟩
  simpa only [e,Subgroup.coe_one,one_mul] using w.remainder_mul a

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace L]
    [TopologicalSpace T] [TopologicalSpace H] (inc : Continuous w.incl) (pr : Continuous w.proj)

def coordinates (inc : Continuous w.incl) (pr : Continuous w.proj) :
    A ≃ₜ w.proj.ker × L where
  toFun a := (w.remainder a,w.proj a)
  invFun x := x.1.val * w.incl x.2
  left_inv := w.remainder_mul
  right_inv x := by
    have e : w.proj (x.1.val * w.incl x.2) = x.2 := by
      rw [map_mul,w.left,MonoidHom.mem_ker.mp x.1.property,one_mul]
    refine Prod.ext (Subtype.ext ?_) e
    change x.1.val * w.incl x.2 * (w.incl (w.proj (x.1.val * w.incl x.2)))⁻¹ = x.1.val
    rw [e,mul_inv_cancel_right]
  continuous_toFun := ((continuous_id.mul (inc.comp pr).inv).subtype_mk _).prodMk pr
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul (inc.comp continuous_snd)

include inc pr in
theorem closed_combine {i : w.proj.ker →* T} {j : L →* H}
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) : IsClosedEmbedding (w.combine i j) :=
  (hi.prodMap hj).comp (w.coordinates inc pr).isClosedEmbedding

end
end ACSP.Detection.Factor
