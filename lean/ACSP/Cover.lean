import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Data.Nat.Prime.Basic

/-!
# Why a multiplicity space in the local argument forces characteristic two

A nonsplit topological double cover cannot have a proper open subgroup
surjecting onto the base. Apply this to a stabilizer in the multiplicity space.
This only uses nonsplitting for *continuous* homomorphisms.
-/

namespace ACSP.Cover

variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]

structure DoubleCover (p : E →* H) (σ : E) : Prop where
  continuous : Continuous p
  isOpen : IsOpenMap p
  onto : Function.Surjective p
  ker : ∀ e : E, p e = 1 ↔ e = 1 ∨ e = σ
  nonsplit : ¬ ∃ s : H →* E, Continuous s ∧ ∀ h, p (s h) = h

variable {p : E →* H} {σ : E} (c : DoubleCover p σ)
include c

theorem open_surjective (U : Subgroup E) (op : IsOpen (U : Set E))
    (surj : ∀ h : H, ∃ u ∈ U, p u = h) : U = ⊤ := by
  have sign : σ ∈ U := by
    by_contra missing
    let q := p.comp U.subtype
    have inj : Function.Injective q := by
      intro a b h
      have k : p ((a : E) * (b : E)⁻¹) = 1 := by
        rw [map_mul, map_inv, mul_inv_eq_one]
        exact h
      rcases (c.ker _).mp k with one | bad
      · exact Subtype.ext (mul_inv_eq_one.mp one)
      · exact (missing (bad ▸ U.mul_mem a.property (U.inv_mem b.property))).elim
    have onto : Function.Surjective q := by
      intro h
      obtain ⟨u,hu,r⟩ := surj h
      exact ⟨⟨u,hu⟩,r⟩
    let e : U ≃* H := MulEquiv.ofBijective q ⟨inj,onto⟩
    have ci : Continuous e.symm :=
      (e.toEquiv.toHomeomorphOfContinuousOpen (c.continuous.comp continuous_subtype_val)
        (c.isOpen.comp op.isOpenMap_subtype_val)).symm.continuous
    exact c.nonsplit ⟨U.subtype.comp e.symm.toMonoidHom,
      continuous_subtype_val.comp ci, fun h => e.apply_symm_apply h⟩
  apply top_unique
  intro x _
  obtain ⟨u,hu,h⟩ := surj (p x)
  have k : p (x * u⁻¹) = 1 := by rw [map_mul, map_inv, mul_inv_eq_one, h]
  have m : x * u⁻¹ ∈ U := by
    rcases (c.ker _).mp k with r|r
    · rw [r]; exact U.one_mem
    · rw [r]; exact sign
  simpa using U.mul_mem m hu

/-- The images of the lifted operators fixing v generate H. Thus the
stabilizer maps onto H. The sign acts as minus one by the Weil action. -/
theorem characteristic_two (k : Type*) [Field k] (ℓ : ℕ) [CharP k ℓ]
    {M : Type*} [AddCommGroup M] [Module k M] [MulAction E M]
    (v : M) (nz : v ≠ 0) (smooth : IsOpen (MulAction.stabilizer E v : Set E))
    (lifts : ∀ h : H, ∃ e : E, e • v = v ∧ p e = h)
    (negative : σ • v = -v) : ℓ = 2 := by
  have full := open_surjective c (MulAction.stabilizer E v) smooth lifts
  have fixed : σ • v = v := show σ ∈ MulAction.stabilizer E v by rw [full]; trivial
  have two : (2 : k) • v = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact negative.symm.trans fixed
  have zero : (2 : k) = 0 := by
    by_contra ne
    apply nz
    calc
      v = (2 : k)⁻¹ • (2 : k) • v := (inv_smul_smul₀ ne v).symm
      _ = 0 := by rw [two, smul_zero]
  have dvd : ℓ ∣ 2 := (CharP.cast_eq_zero_iff k ℓ 2).mp (by simpa using zero)
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h|h
  · have : (1 : k) = 0 := by simpa using (CharP.cast_eq_zero_iff k ℓ 1).mpr (by rw [h])
    exact (one_ne_zero this).elim
  exact h

end ACSP.Cover
