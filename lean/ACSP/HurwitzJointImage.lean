import ACSP.HurwitzSixShears

/-! # Separating the cubic factor

Lift the image of the cubic kernel back to the symplectic group.
It contains the cusp rotation and is stable under conjugation by
both split generators.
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

open Words Presentation LevelSpace
open scoped commutatorElement
local notation "W₃" => Vec (Fin 3) F
variable (C : CentralQuotient F G) (φ : H →* G)

def kernelImage : Subgroup J₃ := (cubic.ker.map φ).comap C.π

theorem joint_onto (full : kernelImage C φ = ⊤) : Function.Surjective (cubic.prod φ) := by
  rintro ⟨c,g⟩
  let v := B^c.toAdd.val
  have hv : cubic v = c := by
    rw [show v = B^c.toAdd.val from rfl,map_pow,B,cubic_generator]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,nsmul_eq_mul]
    change (c.toAdd.val : ZMod 3) * 1 = _
    rw [mul_one,ZMod.natCast_zmod_val]
  obtain ⟨u,hu⟩ := C.onto ((φ v)⁻¹*g)
  have mem : u ∈ kernelImage C φ := by rw [full]; trivial
  obtain ⟨x,hx,ex⟩ := mem
  have q : cubic x = 1 := MonoidHom.mem_ker.mp hx
  refine ⟨v*x,Prod.ext ?_ ?_⟩
  · change cubic (v*x) = c
    rw [map_mul,hv,q,mul_one]
  change φ (v*x) = g
  rw [map_mul,ex,hu,mul_inv_cancel_left]

variable (s : Gen → GroupSp (Fin 3) F) (lift : ∀ w, φ (PresentedGroup.of w) = C.π (s w))
include lift

theorem image_rotation
    (eq : s false ^ 4 * s true ^ 3 = reversedExchange F * (s true ^ 3 * s false ^ 4)) :
    reversedExchange F ∈ kernelImage C φ := by
  refine ⟨rotation,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [rotation,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  rw [rotation,inv_pow,inv_inv,map_commutatorElement,map_pow,map_pow,A,B,lift,lift,
    ← map_pow,← map_pow,← map_commutatorElement,commutatorElement_def,eq]
  simp [← mul_assoc]

theorem image_direction (v : W₃) (hv : trv v (-1) ∈ kernelImage C φ) (w : Gen) :
    trv (act (s w) v) (-1) ∈ kernelImage C φ := by
  obtain ⟨x,hx,eq⟩ := hv
  rw [trv_conjugate]
  refine ⟨PresentedGroup.of w * x * (PresentedGroup.of w)⁻¹,
    Subgroup.Normal.conj_mem (inferInstance : cubic.ker.Normal) x hx _,?_⟩
  rw [map_mul,map_mul,map_inv,eq,lift,map_mul,map_mul,map_inv]

end
end ACSP.Hurwitz.FiniteModel
