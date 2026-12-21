import ACSP.UnitBound

/-!
# Contributions at the fixed exceptional places

At a place of residue characteristic different from p, the
principal units have only finite continuous quotients of order
prime to p. The order of the residue unit group gives a bound
independent of the character. Multiply the bounds over the
fixed set of places.
-/
namespace ACSP.TwoLines
noncomputable section

structure Exceptional (p : ℕ) where
  U : Type
  [group : Group U]
  [space : TopologicalSpace U]
  F : Type
  [res : Group F]
  [fin : Finite F]
  red : U →* F
  orders : ∀ N : Subgroup red.ker, N.Normal → IsOpen (N : Set red.ker) → ¬p ∣ N.index
  value : U

attribute [instance] Exceptional.group Exceptional.space Exceptional.res Exceptional.fin

namespace Exceptional
variable {p : ℕ} {k J : Type} [Field k] [Fintype J]

theorem contribution (E : Exceptional p) (χ : E.U →* kˣ) (lc : IsLocallyConstant χ) :
    ∃ c : ℕ, ¬p ∣ c ∧ (χ E.value ^ Nat.card E.F) ^ c = 1 := by
  let f := χ.comp E.red.ker.subtype
  have hf : IsLocallyConstant f := lc.comp_continuous continuous_subtype_val
  have mem : E.value ^ Nat.card E.F ∈ E.red.ker := by
    rw [MonoidHom.mem_ker,map_pow]
    exact pow_card_eq_one'
  refine ⟨f.ker.index,E.orders _ f.normal_ker (hf.isOpen_fiber 1),?_⟩
  have h := MonoidHom.mem_ker.mp (f.ker.pow_index_mem ⟨_,mem⟩)
  rw [map_pow] at h
  rw [← map_pow]
  exact h

def exponent (E : J → Exceptional p) : ℕ := ∏ i, Nat.card (E i).F

theorem positive (E : J → Exceptional p) : 0 < exponent E :=
  Finset.prod_pos fun _ _ => Nat.card_pos

theorem prime_to_product [hp : Fact p.Prime] (c : J → ℕ)
    (cop : ∀ i, ¬p ∣ c i) : ¬p ∣ ∏ i, c i := by
  classical
  suffices h : ∀ s : Finset J, ¬p ∣ ∏ i ∈ s, c i from h _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hp.out.not_dvd_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,hp.out.dvd_mul]
    exact not_or.mpr ⟨cop i,ih⟩

theorem total [Fact p.Prime] (E : J → Exceptional p)
    (χ : ∀ i, (E i).U →* kˣ) (lc : ∀ i, IsLocallyConstant (χ i)) :
    ∃ c : ℕ, ¬p ∣ c ∧ ((∏ i, χ i (E i).value) ^ exponent E) ^ c = 1 := by
  choose c cop kill using fun i => (E i).contribution (χ i) (lc i)
  refine ⟨∏ i, c i,prime_to_product c cop,?_⟩
  rw [← pow_mul,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  have hi' := kill i
  rw [← pow_mul] at hi'
  apply orderOf_dvd_iff_pow_eq_one.mp
  have h := orderOf_dvd_iff_pow_eq_one.mpr hi'
  exact h.trans (Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun j => Nat.card (E j).F) hi)
    (Finset.dvd_prod_of_mem c hi))

end Exceptional
end
end ACSP.TwoLines
