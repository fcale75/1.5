import ACSP.DepthRecursion

/-! # Arbitrary symplectic similitudes reduce to the diagonal one -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem normalize (ρ : GroupSp I P →* V ≃ₗ[k] V) (D : Vec I P ≃ₗ[P] Vec I P)
    {s : Pˣ} (mult : ∀ x y, form (D x) (D y) = s.val * form x y)
    (E : V ≃ₗ[k] V) (conj : ∀ g h : GroupSp I P, (∀ x, D (act g x) = act h (D x)) →
      ∀ y, E (ρ g y) = ρ h (E y)) :
    ∃ T : V ≃ₗ[k] V, ∀ g x, T (ρ g x) = ρ (change s g) (T x) := by
  let f := D.toLinearMap.comp (scale s⁻¹)
  have pres (x y : Vec I P) : form (f x) (f y) = form x y := by
    change form (D (scale s⁻¹ x)) (D (scale s⁻¹ y)) = _
    rw [mult,multiplier,← mul_assoc,Units.mul_inv,one_mul]
  let r : GroupSp I P := ⟨_,Hermitian.RowModel.symplectic_of_preserves _ pres⟩
  have e (x : Vec I P) : act r (scale s x) = D x := by
    have q : act r (scale s x) = f (scale s x) := LinearMap.toMatrix'_mulVec _ _
    rw [q]
    change D (scale s⁻¹ (scale s x)) = D x
    rw [undo]
  have a (g : GroupSp I P) (x : Vec I P) :
      D (act g x) = act (r * change s g * r⁻¹) (D x) := by
    rw [← e x,act_mul,← act_mul r⁻¹ r,inv_mul_cancel,act_one,act_mul,change_act,e]
  refine ⟨E.trans (ρ r⁻¹),fun g x => ?_⟩
  change ρ r⁻¹ (E (ρ g x)) = ρ (change s g) (ρ r⁻¹ (E x))
  rw [conj g _ (a g),← LinearEquiv.mul_apply,← map_mul,← mul_assoc,
    inv_mul_cancel_left,map_mul,LinearEquiv.mul_apply]

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)
variable {s : (v.adicCompletion F)ˣ} {t : ℤ} (val : Valued.v s.val = WithZero.exp (-t))
    (odd : t % 2 = 1)

variable (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))

include p fin vis val odd sm in
theorem similitude_recursion (D : Vec I K ≃ₗ[K] Vec I K)
    (mult : ∀ x y, form (D x) (D y) = s.val * form x y)
    (E : V ≃ₗ[k] V) (conj : ∀ g h : GroupSp I K, (∀ x, D (act g x) = act h (D x)) →
      ∀ y, E (ρ g y) = ρ h (E y)) :
    let h := fun j : ℕ => finrank k (fixedSpace (R).toSubring (π.val^j) ρ)
    ∀ j : ℕ, 0 < j → h (j+1) = h j + (Q₀)^(j-1)*(h 2 - h 1) := by
  obtain ⟨T,tw⟩ := normalize ρ D mult E conj
  exact tower_recursion v A i p ρ fin vis val odd T tw sm

end
end ACSP.Sp.Parameter.Depth
