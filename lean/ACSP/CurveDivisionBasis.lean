import ACSP.CurveOddTorsion
import ACSP.CurvePrimeTate
import Mathlib.Algebra.Module.ZMod

/-! # Choosing successive division points above a basis of E[p] -/
namespace ACSP.Inversion.HamiltonCurve
open Module Filter Topology
open scoped Classical Matrix
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {p : ℕ} [hp : Fact p.Prime]


structure DivisionBasis (k : Type) [Field k] [CharP k 2] (p : ℕ) where
  e : ℕ → Fin 2 → Points k
  zero : ∀ i, e 0 i = 0
  step : ∀ n i, p • e (n+1) i = e n i
  independent : ∀ z : Fin 2 → ℤ, ∑ i, z i • e 1 i = 0 → ∀ i, (p : ℤ) ∣ z i

namespace DivisionBasis

theorem basis_mod (V : Type) [AddCommGroup V] [Module (ZMod p) V]
    (count : Nat.card V = p^2) :
    ∃ b : Fin 2 → V, ∀ z : Fin 2 → ℤ, ∑ i, z i • b i = 0 → ∀ i, (p : ℤ) ∣ z i := by
  have : Finite V := (Nat.card_pos_iff.mp (count.symm ▸ pow_pos hp.out.pos 2)).2
  let _ := Fintype.ofFinite V
  have : Module.Finite (ZMod p) V := .of_finite
  have dim : finrank (ZMod p) V = 2 := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card] at count
    exact Nat.pow_right_injective hp.out.two_le count
  let b := Module.finBasisOfFinrankEq (ZMod p) V dim
  refine ⟨b,fun z hz i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (z i : ZMod p)) _ i
  simpa only [Int.cast_smul_eq_zsmul] using hz

theorem first (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (odd : Odd p) :
    ∃ e : Fin 2 → Points k, (∀ i, p • e i = 0) ∧
      ∀ z : Fin 2 → ℤ, ∑ i, z i • e i = 0 → ∀ i, (p : ℤ) ∣ z i := by
  let V := (p • AddMonoidHom.id (Points k)).ker
  have count : Nat.card V = p^2 := torsion_card k odd
  have killed (x : V) : p • x = 0 := Subtype.ext x.property
  let act : Module (ZMod p) V := AddCommGroup.zmodModule killed
  obtain ⟨b,ind⟩ := @basis_mod p hp V _ act count
  refine ⟨fun i => (b i).val,fun i => (b i).property,fun z hz => ind z ?_⟩
  apply Subtype.ext
  change V.subtype (∑ i, z i • b i) = V.subtype 0
  rw [map_sum,map_zero]
  simpa only [map_zsmul,AddSubgroup.subtype_apply] using hz

def choose (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (odd : Odd p) :
    DivisionBasis k p := by
  let e := (first k odd).choose
  let f : Points k → Points k := Function.surjInv (divide_odd odd)
  let seq : ℕ → Fin 2 → Points k
    | 0 => 0
    | n+1 => fun i => f^[n] (e i)
  refine ⟨seq,fun _ => rfl,?_,(first k odd).choose_spec.2⟩
  rintro (_|n) i
  · exact (first k odd).choose_spec.1 i
  · change p • f^[n+1] (e i) = f^[n] (e i)
    rw [Function.iterate_succ_apply']
    exact Function.surjInv_eq (divide_odd odd) _

end DivisionBasis

end
end ACSP.Inversion.HamiltonCurve
