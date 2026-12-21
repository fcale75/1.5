import ACSP.FiniteTrace

/-!
# The diagonal character at the intermediate level

Write b = π^(q+1). Restriction from 1+bX to 1+π^(2q+1)X
recovers the reduction of the trace matrix. We diagonalize only
modulo b, which is enough for the character.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {F k I : Type*} [Field F] [Field k] [TopologicalSpace F]
    {O : Subring F} {t : ℕ} [Fact t.Prime]
    {π : O} {r : O →+* ZMod t} {ψ : F → kˣ} {ψ₀ : ZMod t → kˣ}

structure Conductor (π : O) (r : O →+* ZMod t) (ψ : F → kˣ) (ψ₀ : ZMod t → kˣ) : Prop where
  nz : π.val ≠ 0
  red : r π = 0
  units : ∀ a, r a ≠ 0 → IsUnit a
  kernel : ∀ a, r a = 0 → π ∣ a
  smooth : IsLocallyConstant ψ
  add : ∀ z w, ψ (z+w) = ψ z * ψ w
  trivial : ∀ z ∈ O, ψ z = 1
  conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O
  induce : ∀ z : O, ψ (π.val⁻¹ * z.val) = ψ₀ (r z)
  plus : ∀ z w, ψ₀ (z+w) = ψ₀ z * ψ₀ w
  nt : ∃ z, ψ₀ z ≠ 1

namespace Conductor
variable (H : Conductor π r ψ ψ₀) [Fintype I] [DecidableEq I]

include H in
theorem reduce (q : ℕ) (z : O) :
    ψ ((π^(q+1)).val⁻¹ * (π^q*z).val) = ψ₀ (r z) := by
  rw [Subring.coe_pow,Subring.coe_mul,Subring.coe_pow,pow_succ,_root_.mul_inv_rev,
    mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero q H.nz),H.induce]

include H in
theorem recover (q : ℕ) (M : Matrix I I O) (d : I → ZMod t)
    (top : ∀ X : Matrix I I O,
      ψ ((π^(q+1)).val⁻¹ * (trace (M * (π^q • X))).val) =
        ψ₀ (trace (diagonal d * r.mapMatrix X))) :
    r.mapMatrix M = diagonal d := by
  ext i j
  have h := top (single j i 1)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,H.reduce,trace_mul_comm,trace_single_mul,
    smul_eq_mul,one_mul,RingHom.mapMatrix_apply,Matrix.map_single,map_one,
    trace_mul_comm,trace_single_mul,smul_eq_mul,one_mul] at h
  exact injective H.plus H.nt h

include H in
theorem unit_difference (a b : O) (ne : r a ≠ r b) :
    (a.val - b.val)⁻¹ ∈ O ∧ a.val ≠ b.val := by
  have nz : r (a-b) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr ne
  obtain ⟨w,hw⟩ := (H.units _ nz).exists_right_inv
  have e : (a.val - b.val) * w.val = 1 := congrArg Subtype.val hw
  exact ⟨(inv_eq_of_mul_eq_one_right e).symm ▸ w.property,
    fun h => ne (congrArg r (Subtype.ext h))⟩

variable [IsTopologicalRing F] [CompactSpace O]

include H in
theorem diagonal_character [Nonempty I] (q : ℕ) (d : I → ZMod t)
    (regular : Function.Injective d)
    (χ : Matrix I I O → kˣ) (plus : ∀ X Y, χ (X+Y) = χ X * χ Y)
    (trivial : ∀ X, χ (π^(q+1) • X) = 1)
    (top : ∀ X, χ (π^q • X) = ψ₀ (trace (diagonal d * r.mapMatrix X))) :
    ∃ (C : GL I O) (a : I → O), r.mapMatrix C.val = 1 ∧ r ∘ a = d ∧
      (∀ i j, i ≠ j → ((a i).val - (a j).val)⁻¹ ∈ O ∧ (a i).val ≠ (a j).val) ∧
      ∀ X, χ (C.inv * X * C.val) =
        ψ ((π^(q+1)).val⁻¹ * (trace (diagonal a * X)).val) := by
  have nz : (π^(q+1)).val ≠ 0 := by rw [Subring.coe_pow]; exact pow_ne_zero _ H.nz
  obtain ⟨M,hM⟩ := finite_trace_dual H.smooth H.add H.conductor nz χ plus trivial
  have red := H.recover q M d (fun X => (hM _).symm.trans (top X))
  have diag : r ∘ M.diag = d := by
    funext i
    exact (congrArg (fun A : Matrix I I (ZMod t) => A i i) red).trans (diagonal_apply_eq d i)
  obtain ⟨C,a,Y,hC,ha,eq⟩ := diagonal_precision r H.units H.red H.kernel M
    (d := M.diag) (by rw [diag]; exact red) (by rw [diag]; exact regular) q
  have res := ha.trans diag
  refine ⟨C,a,hC,res,fun i j ne => H.unit_difference _ _ ?_,fun X => ?_⟩
  · change (r ∘ a) i ≠ (r ∘ a) j
    rw [res]
    exact regular.ne ne
  rw [hM,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,eq,Matrix.add_mul,trace_add,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Subring.coe_add,Subring.coe_mul,mul_add,inv_mul_cancel_left₀ nz,
    H.add,H.trivial _ (trace (Y * X)).property,mul_one]

end Conductor
end ACSP.Picard
