import ACSP.DivisionTwistValue

/-! # Recovering the conductor from two unramified twists -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
open WithZero FiniteIdeles IsLocalRing
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open Weil
variable {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {x : E} {l : E →ₗ[k] k} {d : Dˣ}
    (norm : ∀ u, ‖u‖ = C.absolute u)

variable {ψ : v.adicCompletion F →+ Additive kˣ} {a : ℕ} {δ : ℝ}
local notation "Ψ" => traceCharacter C ψ

open Filter
variable {c q w : kˣ}


variable [CharZero k]

def TwistRatio (ψ : v.adicCompletion F →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (q : kˣ) (a : ℕ) : Prop :=
  ∃ (δ : ℝ) (S : UnitReps D δ) (f : S.I → k) (x : E) (l : E →ₗ[k] k) (z : k),
    0 < δ ∧ δ ≤ 1 ∧ (∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1) ∧ z ≠ 0 ∧
    DualValue C ψ τ q 1 S f x l z ∧
    DualValue C ψ τ q (Units.mk0 2 two_ne_zero) S f x l (2^a * z)

theorem TwistRatio.determines {b : ℕ} (test : TwistRatio C ψ τ q a)
    (eq : FactorExponent C ψ τ q b) : a = b := by
  obtain ⟨δ,S,f,x,l,z,pos,le,small,nz,h,t⟩ := test
  obtain ⟨α,law⟩ := eq
  have base := LocalEquation.read C (law 1) pos le small h
  have twice := LocalEquation.read C (law _) pos le small t
  rw [one_pow,mul_one] at base
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,mul_comm α.val,mul_assoc,← base] at twice
  have e : (2 : ℕ)^a = 2^b := by exact_mod_cast mul_right_cancel₀ nz twice
  exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) e

variable [IsUltrametricDist D] [ProperSpace D] [Nontrivial E]
    (odd : AwayFromTwo v) (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ)

include norm odd hp in
theorem FactorExponent.test (last : LastUnit τ d) (eq : FactorExponent C ψ τ q a) :
    TwistRatio C ψ τ q a := by
  classical
  obtain ⟨α,law⟩ := eq
  obtain ⟨S⟩ := unit_reps (D := D) last.pos
  obtain ⟨i,_⟩ := S.cover 1 norm_one
  let f : S.I → k := fun j => if i = j then 1 else 0
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  have nd : shellDirect C τ 1 S 1 f x ≠ 0 := by
    apply smul_ne_zero (div_ne_zero (Units.ne_zero _) S.card_ne)
    have e : directSum τ S 1 f x = τ (S.rep i * 1)⁻¹ x := by simp [directSum,f]
    rw [e]
    exact (map_ne_zero_iff _ (τ _).injective).mpr nx
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k _).mp nd)
  refine ⟨_,S,f,x,l,_,last.pos,last.principal.le,last.closer,mul_ne_zero α.ne_zero hl,?_,?_⟩
  · simpa only [one_pow,mul_one] using
      LocalEquation.dualValue C norm odd hp last (law 1) S f x l
  have h := LocalEquation.dualValue C norm odd hp last (law (Units.mk0 2 two_ne_zero)) S f x l
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_mk0,mul_comm α.val,mul_assoc] at h
  exact h

variable [IsAlgClosed k] [FiniteDimensional k E] (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)

include norm odd hp irr in
theorem twistRatio_iff (sm : Smooth τ) (move : ∃ u ∈ principalUnits D, τ u ≠ 1) :
    TwistRatio C ψ τ q a ↔ FourierExponent C τ a := by
  obtain ⟨d,last⟩ := last_unit sm move
  constructor
  · intro h
    obtain ⟨⟨b,hb,_⟩,_⟩ := unique_fourier_exponent C norm irr odd sm move
    exact (TwistRatio.determines C h (hb.factor C norm irr odd hp last q)).symm ▸ hb
  intro h
  exact (h.factor C norm irr odd hp last q).test C norm odd hp last

end
end ACSP.OddDivision
