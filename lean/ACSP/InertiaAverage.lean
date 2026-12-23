import ACSP.ArtinParameter

/-! # Averaging over the image of a higher ramification group

The sum of the matrices is a multiple of an idempotent. It commutes with
every operator normalizing the image and with monodromy. -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix LocalInertia
noncomputable section
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

namespace LocalOperators

def matrixSum (S : Finset (G)) : M := ∑ g ∈ S, g.val

theorem permuteSum (S : Finset (G)) (f : G → G)
    (inj : Function.Injective f) (h : ∀ g ∈ S, f g ∈ S) :
    ∑ g ∈ S, (f g).val = matrixSum S := by
  classical
  have sub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
    exact h g hg
  have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective S inj).ge
  exact (Finset.sum_image (f := fun g : G => g.val) inj.injOn).symm.trans
    (congrArg matrixSum eq)

theorem left_sum {S : Finset (G)} (g : G) (h : ∀ a ∈ S, g*a ∈ S) :
    g.val * matrixSum S = matrixSum S := by
  unfold matrixSum
  rw [Finset.mul_sum]
  exact permuteSum S (g * ·) (mul_right_injective g) h

theorem conj_sum {S : Finset (G)} (g : G) (h : ∀ a ∈ S, g*a*g⁻¹ ∈ S) :
    Commute g.val (matrixSum S) := by
  have eq := permuteSum S (fun a => g*a*g⁻¹)
    ((mul_left_injective _).comp (mul_right_injective g)) h
  simp only [Units.val_mul,← Finset.sum_mul,← Finset.mul_sum] at eq
  have e : g.val * matrixSum S * (g⁻¹).val = matrixSum S := eq
  change g.val * matrixSum S = matrixSum S * g.val
  simpa only [mul_assoc,Units.inv_mul,mul_one] using congrArg (· * g.val) e

theorem square_sum {S : Finset (G)} (h : ∀ g ∈ S, ∀ a ∈ S, g*a ∈ S) :
    matrixSum S * matrixSum S = (S.card : ℂ) • matrixSum S := by
  conv => lhs; lhs; unfold matrixSum
  rw [Finset.sum_mul]
  calc
    _ = ∑ _g ∈ S, matrixSum S := Finset.sum_congr rfl fun g hg => left_sum g (h g hg)
    _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]

end LocalOperators
end
end ACSP.LocalGroups
