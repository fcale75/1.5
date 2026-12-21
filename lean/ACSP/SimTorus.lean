import ACSP.SimContraction
import ACSP.PadicCharacter
import Mathlib.Algebra.Group.Submonoid.Finite

/-!
# Compact generators for the diagonal torus

In each coordinate take the integral units, the uniformizer and
its inverse. The product over the places and the multiplier is
compact and generates as a monoid.
-/
namespace ACSP.Picard.Sim
noncomputable section

variable {t : ℕ} [Fact t.Prime]

def primeUnit (t : ℕ) [Fact t.Prime] := Units.mk0 (t:ℚ_[t]) (padic_nz t)
def units (t : ℕ) [Fact t.Prime] : ℤ_[t]ˣ →* ℚ_[t]ˣ :=
  Units.map PadicInt.Coe.ringHom.toMonoidHom

theorem integral_decomposition (x : ℚ_[t]ˣ) (h : x.val ∈ PadicInt.subring t) :
    ∃ u : ℤ_[t]ˣ, ∃ n : ℕ, x = units t u * primeUnit t ^ n := by
  let a : ℤ_[t] := ⟨x.val,h⟩
  have nz : a ≠ 0 := PadicInt.coe_ne_zero.mp x.ne_zero
  refine ⟨PadicInt.unitCoeff nz,a.valuation,Units.ext ?_⟩
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  have e := congrArg (fun z : ℤ_[t] => (z:ℚ_[t])) (PadicInt.unitCoeff_spec nz)
  rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast] at e
  exact e

theorem field_generators (t : ℕ) [Fact t.Prime] :
    ∃ S : Set ℚ_[t]ˣ, IsCompact S ∧ 1 ∈ S ∧ Submonoid.closure S = ⊤ := by
  let S := insert (primeUnit t) (insert (primeUnit t)⁻¹ (Set.range (units t)))
  have ct : Continuous (units t) := Units.continuous_map
    (f := PadicInt.Coe.ringHom.toMonoidHom) continuous_subtype_val
  have inc (u : ℤ_[t]ˣ) : units t u ∈ S := .inr (.inr ⟨u,rfl⟩)
  refine ⟨S,((isCompact_range ct).insert _).insert _,by simpa using inc 1,?_⟩
  apply (Submonoid.eq_top_iff' _).mpr
  intro x
  rcases padic_valuation x.val with h|h
  · obtain ⟨u,n,rfl⟩ := integral_decomposition x h
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (inc u))
      (Submonoid.pow_mem _ (Submonoid.subset_closure (.inl rfl)) n)
  · rw [← Units.val_inv_eq_inv_val] at h
    obtain ⟨u,n,e⟩ := integral_decomposition x⁻¹ h
    rw [← inv_inv x,e,mul_inv_rev,← inv_pow,← map_inv]
    exact Submonoid.mul_mem _
      (Submonoid.pow_mem _ (Submonoid.subset_closure (.inr (.inl rfl))) n)
      (Submonoid.subset_closure (inc _))

theorem generators (t : ℕ) [Fact t.Prime] (I : Type) [Finite I] :
    ∃ S : Set (Torus ℚ_[t] I), IsCompact S ∧ Submonoid.closure S = ⊤ := by
  obtain ⟨S,cp,one,gen⟩ := field_generators t
  let R := Set.univ.pi (fun _ : Fin 3 => S)
  let A := Set.univ.pi (fun _ : I => R)
  have r : 1 ∈ R := fun _ _ => one
  have a : 1 ∈ A := fun _ _ => r
  have cr : IsCompact R := isCompact_univ_pi fun _ => cp
  have ca : IsCompact A := isCompact_univ_pi fun _ => cr
  have gr : Submonoid.closure R = ⊤ := by
    unfold R
    rw [Submonoid.closure_pi (fun _ => one),gen,Submonoid.pi_top]
  have ga : Submonoid.closure A = ⊤ := by
    unfold A
    rw [Submonoid.closure_pi (fun _ => r),gr,Submonoid.pi_top]
  exact ⟨S ×ˢ A,cp.prod ca,by rw [Submonoid.closure_prod one a,gen,ga]; simp⟩

end
end ACSP.Picard.Sim
