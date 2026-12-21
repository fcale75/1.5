import ACSP.AffineGroupPoints

/-! # Integrality and congruence are tested on algebra generators -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section
namespace AffineGroup
open WithConv
variable (R : Type) [CommRing R] [HopfAlgebra ℤ R]

variable [Algebra.FiniteType ℤ R]
    (s : Finset R) (gen : Algebra.adjoin ℤ (s : Set R) = ⊤)

include gen in
omit [Algebra.FiniteType ℤ R] in
theorem integral (x : Points R ℚ) (hx : ∀ a : s, ∃ z : ℤ, x.ofConv a.val = z) :
    x ∈ (base R ℚ).range := by
  have all (a : R) : ∃ z : ℤ, x.ofConv a = z := by
    have mem : a ∈ Algebra.adjoin ℤ (s : Set R) := by rw [gen]; trivial
    induction mem using Algebra.adjoin_induction with
    | mem a ha => exact hx ⟨a,ha⟩
    | algebraMap z => exact ⟨z,x.ofConv.commutes z⟩
    | add a b _ _ h k =>
      obtain ⟨u,hu⟩ := h
      obtain ⟨v,hv⟩ := k
      exact ⟨u+v,by rw [map_add,hu,hv,Int.cast_add]⟩
    | mul a b _ _ h k =>
      obtain ⟨u,hu⟩ := h
      obtain ⟨v,hv⟩ := k
      exact ⟨u*v,by rw [map_mul,hu,hv,Int.cast_mul]⟩
  choose f hf using all
  let h : R →+* ℤ := {
    toFun := f
    map_one' := Int.cast_injective (α := ℚ) (by rw [← hf,map_one,Int.cast_one])
    map_zero' := Int.cast_injective (α := ℚ) (by rw [← hf,map_zero,Int.cast_zero])
    map_mul' := fun a b => Int.cast_injective (α := ℚ)
      (by rw [Int.cast_mul,← hf,← hf,← hf,map_mul])
    map_add' := fun a b => Int.cast_injective (α := ℚ)
      (by rw [Int.cast_add,← hf,← hf,← hf,map_add]) }
  let g : R →ₐ[ℤ] ℤ := { h with commutes' := fun z => by simp }
  exact ⟨toConv g,WithConv.ext (AlgHom.ext fun a => (hf a).symm)⟩

include gen in
theorem congruent (n : ℕ+) (x : Points R ℤ) :
    x ∈ (level R n).toSubgroup ↔
      ∀ a : s, (n.val : ℤ) ∣ x.ofConv a.val - (1 : Points R ℤ).ofConv a.val := by
  refine ⟨fun h a => (level_iff R n x).mp h a.val,fun h => ?_⟩
  change base R (ZMod n.val) x = 1
  rw [← map_one (base R (ZMod n.val))]
  apply WithConv.ext
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro a ha
  rw [base_apply,base_apply,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h ⟨a,ha⟩

def model (gen : Algebra.adjoin ℤ (s : Set R) = ⊤) :
    AffineCoordinates (base R ℚ) (reductions R) s where
  injective := rational_injective R
  coords x a := x.ofConv a.val
  values x a := x.ofConv a.val
  agree x := funext fun _ => base_apply R x _
  integral := integral R s gen
  congruent := congruent R s gen

end AffineGroup
end
end ACSP.Arithmetic.Principal
