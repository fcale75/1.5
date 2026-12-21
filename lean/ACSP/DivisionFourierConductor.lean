import ACSP.PrimitiveTraceCharacter

/-! # The exact Fourier shell of an irreducible quaternion representation -/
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

include norm in
theorem reduced_lt (a b : D) :
    Valued.v (C.nrd a) < Valued.v (C.nrd b) ↔ ‖a‖ < ‖b‖ := by
  rw [← Valued.toNormedField.norm_lt_iff,norm a,norm b,absolute,absolute]
  exact ⟨Real.sqrt_lt_sqrt (norm_nonneg _),fun h =>
    lt_of_not_ge fun he => h.not_ge (Real.sqrt_le_sqrt he)⟩

include norm in
theorem last_exponent (last : LastUnit τ d) :
    ∃ s : ℕ, 0 < s ∧ Valued.v (C.nrd (d.val-1)) = exp (-(s : ℤ)) := by
  have small := (reduced_lt C norm (d.val-1) 1).mpr
    (by rw [norm_one]; exact last.principal)
  rw [show C.nrd 1 = 1 by simp [nrd],map_one] at small
  have nz : Valued.v (C.nrd (d.val-1)) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero _).mp (norm_pos_iff.mp last.pos))
  let m := log (Valued.v (C.nrd (d.val-1)))
  have eq : Valued.v (C.nrd (d.val-1)) = exp m := (exp_log nz).symm
  rw [eq,← exp_zero (M := ℤ),exp_lt_exp] at small
  refine ⟨(-m).toNat,by omega,?_⟩
  rw [eq,exp_inj]
  omega

variable [IsUltrametricDist D]

include norm in
theorem fourier_shell (odd : AwayFromTwo v) {ψ : v.adicCompletion F →+ Additive kˣ}
    (hψ : PrimitiveLocal (F := F) (v := v) (k := k) ψ)
    (last : LastUnit τ d) (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    {s : ℕ} (lev : Valued.v (C.nrd (d.val-1)) = exp (-(s : ℤ)))
    {y : D} (h : unitSupport (traceCharacter C ψ) τ x l y) : y ∈ shell C (2+s) := by
  obtain ⟨z,sz,nz⟩ := trace_boundary C odd hψ
  have tr (t : D) (ht : ‖t‖ < ‖z‖) : traceCharacter C ψ t = 0 :=
    hψ.1 _ (reducedTrace_integral C _ (((reduced_lt C norm _ _).mpr ht).trans_eq sz))
  have eq : ‖(d.val-1)*y‖ = ‖z‖ := by
    rw [norm_mul]
    exact le_antisymm (h.high last z nz) (h.low last irr z tr)
  have e : Valued.v (C.nrd ((d.val-1)*y)) = Valued.v (C.nrd z) := by
    apply le_antisymm <;> rw [← not_lt,reduced_lt C norm,eq] <;> exact lt_irrefl _
  rw [C.nrd_mul,map_mul,lev,sz] at e
  change Valued.v (C.nrd y) = exp ((↑(2+s : ℕ)) : ℤ)
  apply mul_left_cancel₀ (show exp (-(s : ℤ)) ≠ 0 from exp_ne_zero)
  rw [e,← exp_add,exp_inj]
  omega

include norm in
theorem fourier_nonzero [ProperSpace D] (odd : AwayFromTwo v)
    {ψ : v.adicCompletion F →+ Additive kˣ}
    (hψ : PrimitiveLocal (F := F) (v := v) (k := k) ψ) (last : LastUnit τ d) (lx : l x ≠ 0) :
    ∃ y, unitSupport (traceCharacter C ψ) τ x l y := by
  obtain ⟨z,sz,nz⟩ := trace_boundary C odd hψ
  apply unitSupport.exists last lx z nz
  intro t ht
  exact hψ.1 _ (reducedTrace_integral C _ (((reduced_lt C norm _ _).mpr ht).trans_eq sz))

end
end ACSP.OddDivision
