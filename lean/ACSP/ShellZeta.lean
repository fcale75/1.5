import ACSP.ShellIndex

/-! # The local functional equation for a test function on one shell -/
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

variable {ε : ℝ} {c : kˣ}

/-- The direct integral uses the contragredient coefficient and
multiplicative measure giving the units mass one. -/
def shellDirect (τ : Dˣ →* E ≃ₗ[k] E) (w : kˣ) (S : UnitReps D δ)
    (b : Dˣ) (f : S.I → k) (x : E) : E :=
  ((w ^ (-shellIndex C b)).val / (Fintype.card S.I : k)) • directSum τ S b f x

/-- The additive measure gives the integral units volume one. Its ratio
to the multiplicative measure on the shell of b is the square of the
absolute value of the reduced norm. -/
def shellDual (ψ : v.adicCompletion F →+ Additive kˣ)
    (τ : Dˣ →* E ≃ₗ[k] E) (q w : kˣ) (S : UnitReps D δ) (T : UnitReps D ε)
    (b y : Dˣ) (f : S.I → k) (x : E) : E :=
  (((q^2)^(shellIndex C b) * (q^2*w)^(shellIndex C y)).val /
    ((Fintype.card S.I : k) * Fintype.card T.I)) •
    dualSum (traceCharacter C ψ) τ S T b y f x

omit [NumberField F] in
theorem shell_weights (q w : kˣ) (i j : ℤ) (sum : j+i = (a : ℤ)) :
    (q^2)^i * (q^2*w)^j = (q^2*w)^a * w^(-i) := by
  rw [← zpow_natCast (q^2*w) a,← sum,zpow_add,mul_zpow (q^2) w i,zpow_neg,
    mul_assoc _ (_ * _),mul_assoc ((q^2)^i),mul_inv_cancel,mul_one,mul_comm]

include norm in
theorem GaussLaw.zeta [CharZero k] (law : GaussLaw C ψ τ a c)
    (q w : kˣ) (S : UnitReps D δ) (T : UnitReps D ε) (b y : Dˣ) (f : S.I → k)
    (x : E) (res : Resolves (Ψ) τ (y*b) ε) :
    shellDual C ψ τ q w S T b y f x =
      if shellIndex C y + shellIndex C b = a then
        (c * (q^2*w)^a).val • shellDirect C τ w S b f x else 0 := by
  unfold shellDual shellDirect
  rw [law.coefficient C norm S T b y f x res]
  split
  · rename_i eq
    rw [shell_weights q w _ _ eq,Units.val_mul,Units.val_mul,smul_smul,smul_smul]
    congr 1
    have hs := S.card_ne (k := k)
    have ht := T.card_ne (k := k)
    field_simp
  exact smul_zero _

end
end ACSP.OddDivision
