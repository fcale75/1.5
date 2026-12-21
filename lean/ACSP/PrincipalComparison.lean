import ACSP.PrincipalBlocks

/-!
# The quotient between depths n and 2n

Modulo b², multiplication of 1+bX and 1+bY adds X and Y.
All comparisons are on the given vector, so no fixed level is
needed for the ambient representation.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {G B F I J : Type*} [Group G] [CommGroup B] [Field F]
    [Fintype J] [DecidableEq J] {P : Subgroup G} {O : Subring F} {b : O}

theorem entry_mul (b : O) (X Y : Matrix J J O) :
    entry b X * entry b Y - entry b (X + Y) = O.subtype.mapMatrix (b • (b • (X*Y))) := by
  unfold entry
  rw [← map_mul,← map_sub]
  congr 1
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_add]
  abel

namespace Blocks
variable (D : Blocks P b I J B)

def Congr (x y : P) : Prop :=
  D.scalar x.val = D.scalar y.val ∧ ∀ i, ∃ Z : Matrix J J O,
    D.matrix i x.val - D.matrix i y.val = O.subtype.mapMatrix (b • (b • Z))

theorem commute (x y : P) : D.Congr (x*y) (y*x) := by
  refine ⟨by simp [mul_comm],fun i => ?_⟩
  obtain ⟨X,hX⟩ := D.coords x i
  obtain ⟨Y,hY⟩ := D.coords y i
  refine ⟨X*Y - Y*X,?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,hX,hY,smul_sub,smul_sub,map_sub,
    ← entry_mul,← entry_mul,add_comm Y,sub_sub_sub_cancel_right]

theorem add (i : I) (X Y : Matrix J J O) :
    D.Congr (D.block i X * D.block i Y) (D.block i (X+Y)) := by
  refine ⟨by simp only [Subgroup.coe_mul,map_mul,D.scalar_block,one_mul],fun j => ?_⟩
  rw [Subgroup.coe_mul,map_mul]
  by_cases ne : j = i
  · subst j
    rw [D.at_block,D.at_block,D.at_block]
    exact ⟨X*Y,entry_mul _ _ _⟩
  exact ⟨0,by simp [D.off_block _ _ ne]⟩

theorem difference {x y : P} (h : D.Congr x y) (i : I) :
    ∃ Z : Matrix J J O, D.matrix i (y⁻¹*x).val = entry b (b • Z) := by
  obtain ⟨Y,hY⟩ := D.coords y⁻¹ i
  obtain ⟨Z,hZ⟩ := h.2 i
  have e := congrArg (fun A => D.matrix i (y⁻¹ : P).val * A) hZ
  rw [Matrix.mul_sub,← map_mul,← map_mul,Subgroup.coe_inv,inv_mul_cancel,map_one] at e
  refine ⟨(1 + b • Y) * Z,?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_inv,sub_eq_iff_eq_add.mp e,add_comm,entry,
    map_add,map_one,← Matrix.mul_smul,← Matrix.mul_smul,map_mul]
  rw [Subgroup.coe_inv] at hY
  rw [hY]
  rfl

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {ρ : P →* V ≃ₗ[k] V}
    {v : V}

theorem equal_on [Finite I] (deep : ∀ i X, ρ (D.block i (b • X)) v = v)
    {x y : P} (h : D.Congr x y) : ρ x v = ρ y v := by
  choose Z hZ using D.difference h
  have e : ρ (y⁻¹*x) v = v := by
    apply D.by_blocks (fun a => ρ a v = v) (by simp)
      (fun a c ha hc => by rw [map_mul,LinearEquiv.mul_apply,hc,ha]) _
      (by rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,h.1,inv_mul_cancel])
      (fun i => b • Z i) hZ (fun i => deep _ _)
  have eq := congrArg (ρ y) e
  rwa [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left] at eq

theorem char_add [Finite I] (deep : ∀ i X, ρ (D.block i (b • X)) v = v)
    (θ : P →* kˣ) (same : ∀ a c, ρ a v = (c : kˣ).val • v → θ a = c)
    (i : I) (X Y : Matrix J J O) :
    θ (D.block i (X+Y)) = θ (D.block i X) * θ (D.block i Y) := by
  let a := D.block i X * D.block i Y
  let c := D.block i (X+Y)
  have h := D.equal_on deep (D.add i X Y)
  have e : θ (c⁻¹ * a) = 1 := by
    apply same
    rw [map_mul,LinearEquiv.mul_apply,show ρ a v = ρ c v from h,← LinearEquiv.mul_apply,
      ← map_mul,inv_mul_cancel,map_one,Units.val_one,one_smul]
    rfl
  rw [map_mul,map_inv,inv_mul_eq_one] at e
  exact e.trans (map_mul _ _ _)

end Blocks
end ACSP.Picard
