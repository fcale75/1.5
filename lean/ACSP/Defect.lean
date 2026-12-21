import ACSP.Vanishing
import Mathlib.Tactic.Group

/-!
# Testing invariance on the smaller kernel in Lemma 4.2

If b centralizes the local factor downstairs, then u ↦ ξ([u,b])
is a homomorphism on its preimage whenever ξ is invariant. It kills
the kernel, hence descends to the perfect local group. Therefore
every lift of a local element gives zero.
-/

namespace ACSP.Detection
open Kernel
open scoped commutatorElement

variable {E A k : Type*} [Group E] [Group A] [TopologicalSpace E] [Field k]
    {p : E →* A}

def invariant (f : V p.ker k) : Prop :=
  ∀ (g : E) (x : p.ker), f.val ⟨g*x.val*g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property _⟩ = f.val x

omit [TopologicalSpace E] in
theorem comm_mem {t b : E} (h : Commute (p t) (p b)) : ⁅t,b⁆ ∈ p.ker := by
  rw [MonoidHom.mem_ker,map_commutatorElement,h.commutator_eq]

theorem comm_value (f : V p.ker k) (t : E) (x : p.ker) :
    f.val ⟨⁅t,x.val⁆,comm_mem (by rw [MonoidHom.mem_ker.mp x.property]; exact Commute.one_right _)⟩ =
      f.val ⟨t*x.val*t⁻¹,Subgroup.Normal.conj_mem inferInstance _ x.property _⟩ - f.val x := by
  let y : p.ker := ⟨t*x.val*t⁻¹,Subgroup.Normal.conj_mem inferInstance _ x.property _⟩
  change f.val (y*x⁻¹) = f.val y - f.val x
  rw [f.property.1,at_inv,sub_eq_add_neg]

section Local
variable {D L : Type*} [Group D] [Group L] (f : V p.ker k)
    (fixed : invariant f) (j : D →* E) (b : E)
    (comm : ∀ u : D, Commute (p (j u)) (p b))

include comm in
def defect (u : D) : p.ker := ⟨⁅j u,b⁆,comm_mem (comm u)⟩

include fixed in
theorem additive (u v : D) :
    f.val (defect j b comm (u*v)) =
      f.val (defect j b comm u) + f.val (defect j b comm v) := by
  let a := defect j b comm v
  let c : p.ker := ⟨j u*a.val*(j u)⁻¹,Subgroup.Normal.conj_mem inferInstance _ a.property _⟩
  have e : defect j b comm (u*v) = c * defect j b comm u := by
    apply Subtype.ext
    change ⁅j (u*v),b⁆ = (j u*⁅j v,b⁆*(j u)⁻¹)*⁅j u,b⁆
    rw [map_mul]
    simp only [commutatorElement_def]
    group
  have cf : f.val c = f.val a := fixed (j u) a
  rw [e,f.property.1,cf,add_comm]

def defectHom (fixed : invariant f) : D →* Multiplicative k where
  toFun u := .ofAdd (f.val (defect j b comm u))
  map_mul' u v := congrArg Multiplicative.ofAdd (additive f fixed j b comm u v)
  map_one' := by
    have e : defect j b comm 1 = 1 := by
      apply Subtype.ext
      change ⁅j 1,b⁆ = 1
      rw [map_one]
      exact (Commute.one_left _).commutator_eq
    rw [e,at_one]
    rfl

include fixed in
theorem kills_local [Group.IsPerfect L] (r : D →* L) (surj : Function.Surjective r)
    (kernel : ∀ u, r u = 1 → p (j u) = 1) (u : D) :
    f.val (defect j b comm u) = 0 := by
  let χ := defectHom f j b comm fixed
  have kills : r.ker ≤ χ.ker := by
    intro v hv
    let a : p.ker := ⟨j v,kernel v hv⟩
    let d : p.ker := ⟨b*a.val*b⁻¹,Subgroup.Normal.conj_mem inferInstance _ a.property _⟩
    have e : defect j b comm v = a*d⁻¹ := by
      apply Subtype.ext
      change ⁅j v,b⁆ = j v * (b*j v*b⁻¹)⁻¹
      rw [commutatorElement_def]
      group
    change Multiplicative.ofAdd (f.val (defect j b comm v)) = 1
    have df : f.val d = f.val a := fixed b a
    rw [e,f.property.1,at_inv,df,add_neg_cancel]
    rfl
  let ψ := r.liftOfSurjective surj ⟨χ,kills⟩
  have e : ψ (r u) = χ u :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ,kills⟩ _
  have zero : ψ (r u) = 1 :=
    Abelianization.commutator_subset_ker ψ Group.IsPerfect.mem_commutator
  exact congrArg Multiplicative.toAdd (e.symm.trans zero)

end Local
end ACSP.Detection
