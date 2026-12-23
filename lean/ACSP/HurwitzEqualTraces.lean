import ACSP.HurwitzTraceSeparation

/-! # Matching columns for two symplectic representations with the same traces -/
namespace ACSP.Hurwitz.SymplecticTrace
open Matrix Sp
noncomputable section
variable {I K Γ : Type} [Fintype I] [DecidableEq I] [Field K] [Group Γ]
local notation "M₀" => Matrix (I ⊕ I) (I ⊕ I) K
local notation "G₀" => GroupSp I K
local notation "V₀" => Vec I K
variable {ρ τ : Γ →* GroupSp I K}
    (full : Function.Surjective ρ)
    (eq : ∀ x, (ρ x).val.trace = (τ x).val.trace)

include full eq in
theorem second_full [Finite K] : Function.Surjective τ := by
  choose s hs using full
  have inj : Function.Injective (fun g => τ (s g)) := by
    intro g h e
    change τ (s g) = τ (s h) at e
    apply Subtype.ext
    apply separation
    intro a
    have t (b : G₀) : (a.val*b.val).trace = ((τ (s a)).val*(τ (s b)).val).trace := by
      have r := eq (s a * s b)
      rw [map_mul,map_mul,hs,hs] at r
      exact r
    rw [t,t,e]
  intro g
  obtain ⟨h,hg⟩ := Finite.surjective_of_injective inj g
  exact ⟨s h,hg⟩

include full eq in
theorem matching (j i : I ⊕ I) : ∃ Y : M₀, ∀ x, ((τ x).val * Y).trace = (ρ x).val j i := by
  obtain ⟨g,h,e⟩ := difference (K := K) i j
  obtain ⟨a,rfl⟩ := full g
  obtain ⟨b,rfl⟩ := full h
  refine ⟨(τ a).val - (τ b).val,fun x => ?_⟩
  have t (y : Γ) : ((τ x).val * (τ y).val).trace = ((ρ x).val * (ρ y).val).trace := by
    have a := (eq (x*y)).symm
    rw [map_mul,map_mul] at a
    exact a
  rw [mul_sub,trace_sub,t,t,← trace_sub,← mul_sub,e,trace_mul_single]
  simp

variable {j : I ⊕ I} {Y : (I ⊕ I) → Matrix (I ⊕ I) (I ⊕ I) K}
    (test : ∀ i x, ((τ x).val * Y i).trace = (ρ x).val j i)

include test in
theorem columns (onto : Function.Surjective τ) (g : Γ) (i : I ⊕ I) :
    (τ g).val * Y i = ∑ k : I ⊕ I, (ρ g).val k i • Y k := by
  apply separation
  intro a
  obtain ⟨x,rfl⟩ := onto a
  have u : (τ x).val * (τ g).val = (τ (x*g)).val := by rw [map_mul]; rfl
  rw [← Matrix.mul_assoc,u,test,Matrix.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,trace_smul,test,smul_eq_mul]
  rw [map_mul]
  change ((ρ x).val * (ρ g).val) j i = _
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end
end ACSP.Hurwitz.SymplecticTrace
