import ACSP.TowerProduct
import ACSP.FiniteOrbitFixed

/-! # The translation part of an affine action with prescribed sign -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

def cocycles (κ : C →* ℤˣ) (r : ℕ) [Fact r.Prime] : Submodule (ZMod r) (C → ZMod r) where
  carrier := {b | (∀ x y, b (x*y) = b x + κ x • b y) ∧ IsLocallyConstant b}
  zero_mem' := ⟨by simp,IsLocallyConstant.const _⟩
  add_mem' := by
    rintro a b ⟨ha,la⟩ ⟨hb,lb⟩
    exact ⟨fun x y => by simp [ha,hb,smul_add,add_add_add_comm],la.add lb⟩
  smul_mem' := by
    rintro t a ⟨ha,la⟩
    refine ⟨fun x y => ?_,la.comp (fun u => t • u)⟩
    simp only [Pi.smul_apply,ha,smul_add]
    rcases Int.units_eq_one_or (κ x) with h | h <;> simp [h,Units.smul_def]

def translations (κ : C →* ℤˣ) (r : ℕ) [Fact r.Prime] :
    cocycles κ r →ₗ[ZMod r] V κ.ker (ZMod r) where
  toFun b := ⟨fun x => b.val x.val, fun x y => by
    change b.val (x.val*y.val) = b.val x.val + b.val y.val
    rw [b.property.1,MonoidHom.mem_ker.mp x.property,one_smul],
    b.property.2.comp_continuous continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem conjugate (b : cocycles κ r) (x : C) (n : κ.ker) :
    b.val (x*n.val*x⁻¹) = κ x • b.val n.val := by
  have h : b.val 1 = 0 := by simpa using b.property.1 1 1
  have e := b.property.1 x x⁻¹
  rw [mul_inv_cancel,h] at e
  rw [b.property.1,b.property.1,map_mul,MonoidHom.mem_ker.mp n.property,mul_one,
    add_right_comm,← e,zero_add]

theorem all_translations [CompactSpace κ.ker]
    (inf : Infinite (translations κ r).range) :
    ∃ b : ℕ → cocycles κ r,
      Function.Surjective (fun n : κ.ker => fun i => (b i).val n.val) := by
  let D := cocycles κ r × κ.ker
  let P := fun z : D => z.1.val z.2.val = 1
  let R := fun a b : D => b.1.val a.2.val = 0
  suffices h : ∀ s : Finset D, (∀ z ∈ s, P z) → ∃ z, P z ∧ ∀ a ∈ s, R a z by
    obtain ⟨f,hf,lt⟩ := exists_seq_of_forall_finset_exists P R h
    exact ⟨fun i => (f i).1,OddTower.all_values (fun i => translations κ r (f i).1)
      (fun i => (f i).2) hf lt⟩
  intro s _
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun f : (translations κ r).range => fun z : s => f.val.val z.val.2)
  rcases a with ⟨_,x,rfl⟩
  rcases b with ⟨_,y,rfl⟩
  have nz : ∃ n : κ.ker, (x-y).val n.val ≠ 0 := by
    by_contra! hz
    apply ne
    exact Subtype.ext (Subtype.ext (funext fun n => sub_eq_zero.mp (hz n)))
  obtain ⟨n,hn⟩ := nz
  refine ⟨(((x-y).val n.val)⁻¹ • (x-y),n),inv_mul_cancel₀ hn,?_⟩
  intro z hz
  have e : x.val z.2.val = y.val z.2.val := congrFun eq ⟨z,hz⟩
  change ((x-y).val n.val)⁻¹ * (x.val z.2.val - y.val z.2.val) = 0
  rw [e,sub_self,mul_zero]

end
end ACSP.Arithmetic.Dihedral
