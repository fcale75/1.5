import ACSP.LocalShellEquation

/-! # Uniqueness of the local factor from a single ball -/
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

variable [IsUltrametricDist D] [ProperSpace D] [CharZero k] [Nontrivial E]

include norm in
theorem LocalEquation.unique (odd : AwayFromTwo v)
    (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ) (last : LastUnit τ d)
    {α β : kˣ} (left : LocalEquation C ψ τ q w α) (right : LocalEquation C ψ τ q w β) :
    α = β := by
  classical
  obtain ⟨S⟩ := unit_reps (D := D) last.pos
  obtain ⟨i,_⟩ := S.cover 1 norm_one
  let f : S.I → k := fun j => if i = j then 1 else 0
  obtain ⟨x,nx⟩ := exists_ne (0 : E)
  have nd : shellDirect C τ w S 1 f x ≠ 0 := by
    apply smul_ne_zero (div_ne_zero (Units.ne_zero _) S.card_ne)
    have e : directSum τ S 1 f x = τ (S.rep i * 1)⁻¹ x := by
      simp [directSum,f]
    rw [e]
    exact (map_ne_zero_iff _ (τ _).injective).mpr nx
  obtain ⟨A,za,ha,_,ea⟩ := left 1 _ S last.pos (le_of_lt last.principal) last.closer f x
  obtain ⟨B,zb,hb,_,eb⟩ := right 1 _ S last.pos (le_of_lt last.principal) last.closer f x
  have same : A = B := by
    funext j
    by_cases e : j ∈ Set.range (shellIndex C)
    · obtain ⟨y,rfl⟩ := e
      obtain ⟨ε,res⟩ := resolving_radius C norm odd hp last (y*1)
      obtain ⟨T⟩ := unit_reps (D := D) res.pos
      exact (ha y ε T res).trans (hb y ε T res).symm
    exact (za j e).trans (zb j e).symm
  obtain ⟨n,na,nb⟩ := (ea.and eb).exists
  rw [same,nb] at na
  exact Units.ext (smul_left_injective k nd na.symm)

omit [NumberField F] [IsUltrametricDist D] [ProperSpace D] [Nontrivial E] in
theorem exponent_unique {α β : kˣ} {a b : ℕ}
    (eq : ∀ w : kˣ, α * w^a = β * w^b) : a = b := by
  have same : α = β := by simpa using eq 1
  subst β
  have e := congrArg Units.val (mul_left_cancel (eq (Units.mk0 2 two_ne_zero)))
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_mk0] at e
  have h : (2 : ℕ)^a = 2^b := by exact_mod_cast e
  exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) h

end
end ACSP.OddDivision
