import ACSP.LowerInertiaImage

/-! # Each higher group acts trivially or has no fixed vector

This also applies to a twist of Steinberg. The averaging projector
commutes with N, so it splits the entire Weil–Deligne representation. -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix LocalInertia Hermitian
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

namespace LocalOperators
variable (P : LocalOperators v)
    (E : IntermediateField (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F)))
    (u : AlgebraicClosure (v.adicCompletion F)) (i : ℕ)


theorem lower_monodromy : Commute P.monodromy (matrixSum (P.lowerImage E u i)) := by
  change P.monodromy * _ = _ * P.monodromy
  unfold matrixSum
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨g,_,rfl⟩ := (P.mem_lower E u i a).mp ha
  exact (P.comm g).symm.eq

variable [IsGalois (v.adicCompletion F) E]

set_option maxHeartbeats 900000 in
theorem lower_no_fixed (law : P.intertwines) (irr : P.indecomposable)
    (move : ∃ g : inertia (K), g.val ∈ lowerWild E u i ∧ P.inertial g ≠ 1) :
    P.columns (lowerWild E u i) False = ⊥ := by
  let S := P.lowerImage E u i
  let n := (S.card : ℂ)
  have nz : n ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr (show S.Nonempty from ⟨1,P.lower_one E u i⟩)).ne'
  let A := n⁻¹ • matrixSum S
  have idemp : A*A = A := by
    unfold A
    rw [smul_mul_assoc,mul_smul_comm,square_sum (P.lower_mul E u i)]
    exact congrArg (n⁻¹ • ·) (inv_smul_smul₀ nz (matrixSum S))
  have zero : A = 0 := by
    refine (irr A idemp (fun g => (P.lower_inertia E u i g).smul_right n⁻¹)
      ((P.lower_frob E u i law).smul_right n⁻¹)
      ((P.lower_monodromy E u i).smul_right n⁻¹)).resolve_right ?_
    intro one
    obtain ⟨g,hg,ne⟩ := move
    have left : (P.inertial g).val * A = A := by
      unfold A
      rw [mul_smul_comm,left_sum _ (P.lower_mul E u i _
        ((P.mem_lower E u i _).mpr ⟨g,hg,rfl⟩))]
    rw [one,mul_one] at left
    exact ne (Units.ext left)
  apply bot_unique
  intro x hx
  have fixed : matrixSum S *ᵥ x = n • x := by
    rw [matrixSum,Matrix.sum_mulVec]
    calc
      _ = ∑ _g ∈ S, x := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨g,hg,rfl⟩ := (P.mem_lower E u i a).mp ha
        exact hx.1 g hg
      _ = _ := by rw [Finset.sum_const]; exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  have eq : A *ᵥ x = x := by
    unfold A
    rw [Matrix.smul_mulVec,fixed,inv_smul_smul₀ nz]
  rw [zero,zero_mulVec] at eq
  exact eq.symm

end LocalOperators
end
end ACSP.LocalGroups
