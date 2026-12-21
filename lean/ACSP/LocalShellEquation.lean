import ACSP.ShellZeta

/-! # Summing the dual integral over all norm shells -/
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

/-- A test is given by its values on equal small balls in a source
shell. H records the dual integral shell by shell. Only finitely many
of its values contribute. -/
def LocalEquation (ψ : v.adicCompletion F →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (q w γ : kˣ) : Prop :=
  ∀ (b : Dˣ) (δ : ℝ) (S : UnitReps D δ), 0 < δ → δ ≤ 1 →
    (∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1) →
    ∀ (f : S.I → k) (x : E), ∃ H : ℤ → E,
      (∀ j, j ∉ Set.range (shellIndex C) → H j = 0) ∧
      (∀ (y : Dˣ) (ε : ℝ) (T : UnitReps D ε),
        Resolves (traceCharacter C ψ) τ (y*b) ε →
        H (shellIndex C y) = shellDual C ψ τ q w S T b y f x) ∧
      (Function.support H).Finite ∧
      ∀ᶠ n : ℤ in atTop, ∑ j ∈ Finset.Icc (-n) n, H j = γ.val • shellDirect C τ w S b f x

include norm in
theorem GaussLaw.equation [CharZero k] (law : GaussLaw C ψ τ a c)
    (attain : ∃ z : Dˣ, z.val ∈ shell C a) (q w : kˣ) :
    LocalEquation C ψ τ q w (c * (q^2*w)^a) := by
  intro b δ S _ _ _ f x
  let j : ℤ := a - shellIndex C b
  let r := (c * (q^2*w)^a).val • shellDirect C τ w S b f x
  have mem : j ∈ Set.range (shellIndex C) := by
    obtain ⟨z,hz⟩ := attain
    refine ⟨z*b⁻¹,?_⟩
    have e := shellIndex_mul C (z*b⁻¹) b
    rw [inv_mul_cancel_right,(shellIndex_mem C _).mp hz] at e
    unfold j
    omega
  refine ⟨fun i => if i = j then r else 0,fun i hi => ite_eq_right (show i ≠ j from fun h => hi (h.symm ▸ mem)),?_,?_,?_⟩
  · intro y ε T res
    rw [law.zeta C norm q w S T b y f x res]
    simp only [j,r,eq_sub_iff_add_eq]
  · apply (Set.finite_singleton j).subset
    intro i hi
    exact of_not_not fun ne => hi (ite_eq_right ne)
  filter_upwards [eventually_ge_atTop (max j (-j))] with n hn
  have hj : j ∈ Finset.Icc (-n) n := Finset.mem_Icc.mpr (by omega)
  rw [Finset.sum_ite_eq' _ j (fun _ => r),ite_eq_left hj]

include norm in
theorem resolving_radius (odd : AwayFromTwo v)
    (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ) (last : LastUnit τ d) (y : Dˣ) :
    ∃ δ, Resolves (Ψ) τ y δ := by
  obtain ⟨z,sz,nz⟩ := trace_boundary C odd hp
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr fun eq => nz (eq ▸ map_zero _)
  have py := norm_pos_iff.mpr y.ne_zero
  let δ := min ‖d.val-1‖ (‖z‖ / ‖y.val‖)
  refine ⟨δ,lt_min last.pos (div_pos pos py),(min_le_left _ _).trans (le_of_lt last.principal),
    fun u hu => last.closer _ (hu.trans_le (min_le_left _ _)),fun t ht => ?_⟩
  have le : δ * ‖y.val‖ ≤ ‖z‖ := (le_div_iff₀ py).mp (min_le_right _ _)
  exact hp.1 _ (reducedTrace_integral C _ (((reduced_lt C norm _ _).mpr
    (ht.trans_le le)).trans_eq sz))

end
end ACSP.OddDivision
