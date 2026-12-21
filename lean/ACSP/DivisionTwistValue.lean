import ACSP.DivisionLocalFactor

/-! # Evaluating one scalar dual zeta integral

The test function is supported on units. Consequently its direct
integral is unchanged by an unramified twist. We allow an arbitrary
matrix coefficient and an arbitrary locally constant test on units.
-/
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


def DualValue (ψ : v.adicCompletion F →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (q w : kˣ) (S : UnitReps D δ) (f : S.I → k) (x : E) (l : E →ₗ[k] k) (z : k) : Prop :=
  ∃ H : ℤ → k, (∀ j, j ∉ Set.range (shellIndex C) → H j = 0) ∧
    (∀ y : Dˣ, ∃ (ε : ℝ) (T : UnitReps D ε), Resolves (traceCharacter C ψ) τ (y*1) ε ∧
      H (shellIndex C y) = l (shellDual C ψ τ q w S T 1 y f x)) ∧
    ∀ᶠ n : ℤ in atTop, ∑ j ∈ Finset.Icc (-n) n, H j = z

variable {S : UnitReps D δ} {f : S.I → k} {z : k}

theorem LocalEquation.read (eq : LocalEquation C ψ τ q w c)
    (pos : 0 < δ) (le : δ ≤ 1) (small : ∀ u : Dˣ, ‖u.val-1‖ < δ → τ u = 1)
    (val : DualValue C ψ τ q w S f x l z) :
    z = c.val * l (shellDirect C τ 1 S 1 f x) := by
  obtain ⟨A,za,ha,_,ea⟩ := eq 1 δ S pos le small f x
  obtain ⟨H,zero,dual,total⟩ := val
  have agree (j : ℤ) : H j = l (A j) := by
    by_cases im : j ∈ Set.range (shellIndex C)
    · obtain ⟨y,rfl⟩ := im
      obtain ⟨ε,T,res,h⟩ := dual y
      exact h.trans (congrArg l (ha y ε T res).symm)
    rw [zero j im,za j im,map_zero]
  obtain ⟨n,hn,e⟩ := (total.and ea).exists
  have i : shellIndex C 1 = 0 := by
    have h := shellIndex_mul C 1 1
    rw [one_mul] at h
    omega
  rw [← hn,Finset.sum_congr rfl (fun j _ => agree j),← map_sum,e,map_smul,smul_eq_mul]
  simp only [shellDirect,i,neg_zero,zpow_zero]

variable [IsUltrametricDist D] [ProperSpace D]

include norm in
theorem LocalEquation.dualValue (odd : AwayFromTwo v)
    (hp : PrimitiveLocal (F := F) (v := v) (k := k) ψ) (last : LastUnit τ d)
    (eq : LocalEquation C ψ τ q w c) (S : UnitReps D ‖d.val-1‖) (f : S.I → k)
    (x : E) (l : E →ₗ[k] k) :
    DualValue C ψ τ q w S f x l (c.val * l (shellDirect C τ 1 S 1 f x)) := by
  obtain ⟨H,hz,hd,_,total⟩ := eq 1 _ S last.pos (le_of_lt last.principal) last.closer f x
  refine ⟨fun j => l (H j),fun j hj => (congrArg l (hz j hj)).trans (map_zero _),fun y => ?_,?_⟩
  · obtain ⟨ε,res⟩ := resolving_radius C norm odd hp last (y*1)
    obtain ⟨T⟩ := unit_reps (D := D) res.pos
    exact ⟨ε,T,res,congrArg l (hd y ε T res)⟩
  filter_upwards [total] with n hn
  have i : shellIndex C 1 = 0 := by
    have h := shellIndex_mul C 1 1
    rw [one_mul] at h
    omega
  rw [← map_sum,hn,map_smul,smul_eq_mul]
  simp only [shellDirect,i,neg_zero,zpow_zero]

end
end ACSP.OddDivision
