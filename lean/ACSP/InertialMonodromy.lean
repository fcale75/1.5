import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The two Euler spaces of an inertia representation with monodromy -/
namespace ACSP.LocalInertia.Monodromy
open Module
noncomputable section
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    (σ : G →* Module.End k V) (N : Module.End k V)

def fixed : Submodule k V where
  carrier := {v | ∀ g, σ g v = v}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {x y} hx hy g => by rw [map_add,hx,hy]
  smul_mem' := fun a x hx g => by rw [map_smul,hx]

def dualSpace : Submodule k (Module.Dual k V) where
  carrier := {l | (∀ g x, l (σ g x) = l x) ∧ ∀ x, l (N x) = 0}
  zero_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  add_mem' := fun {l m} hl hm => ⟨fun g x => by simp [hl.1 g x,hm.1 g x],
    fun x => by simp [hl.2 x,hm.2 x]⟩
  smul_mem' := fun a l hl => ⟨fun g x => by simp [hl.1 g x],fun x => by simp [hl.2 x]⟩

variable (comm : ∀ g x, σ g (N x) = N (σ g x))

def restricted (comm : ∀ g x, σ g (N x) = N (σ g x)) : Module.End k (fixed σ) :=
  N.restrict (fun x hx g => by rw [comm,hx g])

abbrev space (comm : ∀ g x, σ g (N x) = N (σ g x)) := (restricted σ N comm).ker

def onFixed (comm : ∀ g x, σ g (N x) = N (σ g x)) :
    dualSpace σ N →ₗ[k] (restricted σ N comm).dualMap.ker where
  toFun l := ⟨l.val.comp (fixed σ).subtype, LinearMap.mem_ker.mpr <|
    LinearMap.ext fun x => l.property.2 x.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype G] [CharZero k]

theorem onFixed_injective : Function.Injective (onFixed σ N comm) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l zero
  apply Subtype.ext
  ext x
  let y := ∑ g, σ g x
  have hy : y ∈ fixed σ := by
    intro g
    unfold y
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by
      change σ g (σ h x) = σ (g*h) x
      rw [map_mul]
      rfl
  have e : l.val y = 0 :=
    DFunLike.congr_fun (congrArg Subtype.val zero) (⟨y,hy⟩ : fixed σ)
  have nz : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [y,map_sum,l.property.1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left nz

variable [FiniteDimensional k V]

theorem dual_bound : finrank k (dualSpace σ N) ≤ finrank k (space σ N comm) := by
  have le := LinearMap.finrank_le_finrank_of_injective (onFixed_injective σ N comm)
  let A := restricted σ N comm
  have h := A.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at h
  exact le.trans_eq (Nat.add_left_cancel (h.trans A.finrank_range_add_finrank_ker.symm))

omit [Fintype G] [CharZero k] in
theorem space_bound : finrank k (space σ N comm) ≤ finrank k V :=
  (Submodule.finrank_le _).trans (Submodule.finrank_le _)

end
end ACSP.LocalInertia.Monodromy
