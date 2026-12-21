import ACSP.PlaneConjugacy

/-! # Similitudes acting on the rational isometry group of a plane -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

theorem Mult.inv {a : F} {X : (Mat D)ˣ} (h : Mult k a X.val) (n : a ≠ 0) :
    Mult k a⁻¹ (X⁻¹).val := by
  unfold Mult at *
  have m := congrArg (fun M : Mat D => X.inv * M * X.invᴴ) h
  rw [← mul_assoc,← mul_assoc,X.inv_val,one_mul,mul_assoc,← conjTranspose_mul,X.inv_val,
    conjTranspose_one,mul_one,mul_smul_comm,smul_mul_assoc] at m
  exact (eq_inv_smul_iff₀ n).mpr m.symm

def isom (k : F) (D : Type) [DivisionRing D] [StarRing D] [Algebra F D] : Subgroup (Mat D)ˣ where
  carrier := {g | Mult k 1 g.val}
  one_mem' := by change Mult k 1 (1 : Mat D); simp [Mult]
  mul_mem' {g h} (a : Mult k 1 g.val) (b : Mult k 1 h.val) := by
    change Mult k 1 (g.val*h.val)
    simpa using a.mul b
  inv_mem' {g} (a : Mult k 1 g.val) := by
    change Mult k 1 (g⁻¹).val
    simpa using a.inv one_ne_zero

def Sim (k : F) (A : (Mat D)ˣ) : Prop := ∃ t : F, t ≠ 0 ∧ Mult k t A.val

theorem Sim.mul {A C : (Mat D)ˣ} (a : Sim k A) (b : Sim k C) : Sim k (A*C) := by
  obtain ⟨s,ns,hs⟩ := a
  obtain ⟨t,nt,ht⟩ := b
  exact ⟨s*t,mul_ne_zero ns nt,hs.mul ht⟩

theorem Sim.inv {A : (Mat D)ˣ} (a : Sim k A) : Sim k A⁻¹ := by
  obtain ⟨t,nt,ht⟩ := a
  exact ⟨_,inv_ne_zero nt,ht.inv nt⟩

theorem Sim.normalizes {A : (Mat D)ˣ} (a : Sim k A) (g : isom k D) :
    A * g.val * A⁻¹ ∈ isom k D := by
  obtain ⟨t,nt,ht⟩ := a
  have h := (ht.mul (show Mult k 1 g.val.val from g.property)).mul (ht.inv nt)
  rw [mul_one,mul_inv_cancel₀ nt] at h
  exact h

def action {A : (Mat D)ˣ} (a : Sim k A) : isom k D →* isom k D where
  toFun g := ⟨_,a.normalizes g⟩
  map_one' := Subtype.ext (by change A * 1 * A⁻¹ = 1; simp)
  map_mul' g h := Subtype.ext (by
    change A * (g.val * h.val) * A⁻¹ = A * g.val * A⁻¹ * (A * h.val * A⁻¹)
    group)

theorem action_val {A : (Mat D)ˣ} (a : Sim k A) (g : isom k D) :
    (action a g).val * A = A * g.val := mul_inv_cancel_right _ _

theorem action_mul {A C : (Mat D)ˣ} (a : Sim k A) (b : Sim k C) (g : isom k D) :
    action (a.mul b) g = action a (action b g) := by
  apply Subtype.ext
  change (A*C)*g.val*(A*C)⁻¹ = A*(C*g.val*C⁻¹)*A⁻¹
  group

theorem sim_block {v : F × D} (h : Q B k v ≠ 0) :
    ∃ A : (Mat D)ˣ, Sim k A ∧ A.val = H k v := by
  obtain ⟨A,e⟩ := unit_block B h
  exact ⟨A,⟨_,h,e.symm ▸ multiplier B v⟩,e⟩


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
