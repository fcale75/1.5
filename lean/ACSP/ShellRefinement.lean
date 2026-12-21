import ACSP.DivisionLocalFactor

/-! # Refining the test function partition in both integrals -/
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

variable [IsUltrametricDist D] [CharZero k]

/-- Values on the open balls centered at the representatives, extended
by zero off the integral units. -/
def UnitReps.test (S : UnitReps D δ) (f : S.I → k) (u : Dˣ) : k :=
  if h : ‖u.val‖ = 1 then f (S.cover u h).choose else 0

omit [StarRing D] [IsUltrametricDist D] [CharZero k] in
theorem UnitReps.test_rep (S : UnitReps D δ) (f : S.I → k) (i : S.I) :
    S.test f (S.rep i) = f i := by
  rw [UnitReps.test,dite_eq_left (S.norm i)]
  exact congrArg f (S.sep i _ (S.cover _ (S.norm i)).choose_spec).symm

omit [StarRing D] [CharZero k] in
theorem UnitReps.test_near (S : UnitReps D δ) (f : S.I → k)
    {u t : Dˣ} (ht : ‖t.val‖ = 1) (le : δ ≤ 1) (near : ‖u.val - t.val‖ < δ) :
    S.test f u = S.test f t := by
  have hu : ‖u.val‖ = 1 := by
    have lt : ‖u.val-t.val‖ < ‖t.val‖ := ht.symm ▸ near.trans_le le
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne
    rwa [sub_add_cancel,max_eq_right lt.le,ht] at e
  rw [UnitReps.test,UnitReps.test,dite_eq_left hu,dite_eq_left ht]
  have a := (S.cover _ hu).choose_spec
  have b := (S.cover _ ht).choose_spec
  rw [norm_sub_rev] at a
  have e := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a near)
  rw [sub_add_sub_cancel] at e
  have g := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e b)
  rw [sub_add_sub_cancel] at g
  exact congrArg f (S.sep _ _ g)

variable {ε : ℝ}
theorem shellDirect_refine (w : kˣ) (S : UnitReps D δ) (T : UnitReps D ε)
    (fine : ε ≤ δ) (le : δ ≤ 1) (ker : ∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1)
    (b : Dˣ) (f : S.I → k) (x : E) :
    shellDirect C τ w S b f x = shellDirect C τ w T b (fun i => S.test f (T.rep i)) x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  let g := fun u : Dˣ => S.test f u * l (τ (u*b)⁻¹ x)
  have cmp := S.compare T g (by
    intro u t ht near
    rw [max_eq_left fine] at near
    have eq : τ u = τ t := by
      rw [← mul_inv_eq_one,← map_inv,← map_mul]
      apply ker
      rw [Units.val_mul,show u.val * (t⁻¹).val - 1 = (u.val-t.val) * (t⁻¹).val by
        rw [sub_mul,Units.mul_inv],norm_mul,Units.val_inv_eq_inv_val,norm_inv,ht,inv_one,mul_one]
      exact near
    simp only [g,S.test_near f ht le near,map_inv,map_mul,eq])
  simp only [g,UnitReps.test_rep] at cmp
  simp only [map_sub,shellDirect,directSum,map_smul,map_sum,smul_eq_mul,sub_eq_zero]
  have hs := S.card_ne (k := k)
  have ht := T.card_ne (k := k)
  field_simp
  rw [mul_comm _ (Fintype.card T.I : k)]
  exact cmp

include norm in
theorem GaussLaw.refine (law : GaussLaw C ψ τ a c) {r : ℝ}
    (q w : kˣ) (S : UnitReps D δ) (T : UnitReps D ε) (U : UnitReps D r)
    (fine : ε ≤ δ) (le : δ ≤ 1) (ker : ∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1)
    (b y : Dˣ) (f : S.I → k) (x : E) (res : Resolves (Ψ) τ (y*b) r) :
    shellDual C ψ τ q w S U b y f x =
      shellDual C ψ τ q w T U b y (fun i => S.test f (T.rep i)) x := by
  rw [law.zeta C norm _ _ _ _ _ _ _ _ res,law.zeta C norm _ _ _ _ _ _ _ _ res,
    shellDirect_refine C w S T fine le ker b f x]

end
end ACSP.OddDivision
